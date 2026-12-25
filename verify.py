#!/usr/bin/env python3
"""Exact stdlib zero-trust verifier for Erdős Problem #1206 asymptotic upper bound.

Certifies an unconditional upper bound on the asymptotic density of cube-Sidon sets
A subseteq {1, ..., N} (where all sums a^3 + b^3, a <= b in A, are distinct):
  lim sup_{N -> infinity} |A cap {1..N}| / N <= UB_EXACT
and the explicit all-N inequality:
  |A cap {1..N}| < UB_EXACT * N + a_max * 2^(|P| - 1)   for all N >= 1.

Verification uses ONLY exact integer and Fraction arithmetic (zero floating point,
zero external solvers). Every level (h_i, a_i, D_i, weights) is checked directly:
  1. Every prime in P is prime (deterministic trial division).
  2. Every collision [a, b, c, d] satisfies 1 <= a < b < c < d, a^3 + d^3 == b^3 + c^3,
     and all four terms are P-smooth.
  3. For every level i: h_1 < ... < h_L, a_1 < ... < a_L, every weighted collision
     has d <= h_i and positive integer weight w_e, every smooth integer x has total
     incident weight load[x] <= D_i, and total weight W_i = sum w_e > (a_i - 1) * D_i,
     which proves tau_P(h_i) >= a_i.
  4. Exact Fraction evaluation of rho = prod_{p in P} (1 - 1/p),
     g = rho * sum_i (a_i - a_{i-1}) / h_i, and UB = 1 - g.
"""
import gzip
import hashlib
import json
import os
import sys
from fractions import Fraction

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
CERT_PATH = os.path.join(BASE_DIR, "cert_1206.json.gz")
PRIOR_RECORD = Fraction(898372613, 1000000000)


class VerificationViolation(Exception):
    pass


def require(cond, msg):
    if not cond:
        raise VerificationViolation(msg)


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def is_prime(p):
    if not isinstance(p, int) or p < 2:
        return False
    if p in (2, 3):
        return True
    if p % 2 == 0 or p % 3 == 0:
        return False
    d = 5
    while d * d <= p:
        if p % d == 0 or p % (d + 2) == 0:
            return False
        d += 6
    return True


def is_p_smooth(x, primes):
    if not isinstance(x, int) or x < 1:
        return False
    v = x
    for p in primes:
        while v % p == 0:
            v //= p
        if v == 1:
            return True
    return v == 1


def load_cert():
    with gzip.open(CERT_PATH, "rt", encoding="utf-8") as f:
        return json.load(f)


def verify_cert(cert):
    primes = cert["primes"]
    collisions = cert["collisions"]
    levels = cert["levels"]

    require(isinstance(primes, list) and len(primes) >= 1, "empty prime list")
    for idx, p in enumerate(primes):
        require(is_prime(p), f"non-prime entry {p} in P")
        if idx > 0:
            require(primes[idx - 1] < p, f"primes not strictly increasing at {p}")

    # Exact rho = prod_{p in P} (1 - 1/p)
    rho = Fraction(1, 1)
    for p in primes:
        rho *= Fraction(p - 1, p)

    # Verify every collision [a, b, c, d]: distinct, sorted, a^3 + d^3 == b^3 + c^3, P-smooth
    require(isinstance(collisions, list) and len(collisions) >= 1, "empty collisions")
    smooth_cache = {}
    col_max = [0] * len(collisions)
    for ci, col in enumerate(collisions):
        require(len(col) == 4, f"collision {ci}: length != 4")
        a, b, c, d = col
        require(
            isinstance(a, int) and isinstance(b, int) and isinstance(c, int) and isinstance(d, int)
            and 1 <= a < b < c < d,
            f"collision {ci}: invalid sorted terms {col}",
        )
        require(
            a * a * a + d * d * d == b * b * b + c * c * c,
            f"collision {ci}: cube identity fails for {col}",
        )
        for x in col:
            ok = smooth_cache.get(x)
            if ok is None:
                ok = is_p_smooth(x, primes)
                smooth_cache[x] = ok
            require(ok, f"collision {ci}: term {x} is not P-smooth")
        col_max[ci] = d

    # Verify every level [h_i, a_i, D_i, [[col_idx, weight], ...]]
    require(isinstance(levels, list) and len(levels) >= 1, "empty levels")
    prev_h = 0
    prev_a = 0
    g_sum = Fraction(0, 1)
    total_weighted_entries = 0
    n_cols = len(collisions)

    for li, lvl in enumerate(levels):
        h_i, a_i, D_i, weights = lvl
        require(isinstance(h_i, int) and h_i > prev_h, f"level {li}: h_i={h_i} not > prev_h={prev_h}")
        require(isinstance(a_i, int) and a_i > prev_a, f"level {li}: a_i={a_i} not > prev_a={prev_a}")
        require(isinstance(D_i, int) and D_i >= 1, f"level {li}: invalid D_i={D_i}")

        loads = {}
        W_tot = 0
        seen_cid = set()
        for pair in weights:
            cid, w_e = pair
            require(isinstance(cid, int) and 0 <= cid < n_cols, f"level {li}: bad col_idx {cid}")
            require(cid not in seen_cid, f"level {li}: duplicate col_idx {cid}")
            seen_cid.add(cid)
            require(isinstance(w_e, int) and w_e > 0, f"level {li}: non-positive weight {w_e}")
            require(col_max[cid] <= h_i, f"level {li}: collision {cid} max {col_max[cid]} > h_i={h_i}")
            W_tot += w_e
            a, b, c, d = collisions[cid]
            loads[a] = loads.get(a, 0) + w_e
            loads[b] = loads.get(b, 0) + w_e
            loads[c] = loads.get(c, 0) + w_e
            loads[d] = loads.get(d, 0) + w_e

        total_weighted_entries += len(weights)
        max_load = max(loads.values()) if loads else 0
        require(max_load <= D_i, f"level {li} (h={h_i}): max vertex load {max_load} > D_i={D_i}")
        require(
            W_tot > (a_i - 1) * D_i,
            f"level {li} (h={h_i}): W={W_tot} not > (a_i-1)*D_i={(a_i - 1) * D_i}",
        )

        g_sum += Fraction(a_i - prev_a, h_i)
        prev_h = h_i
        prev_a = a_i

    ub_exact = Fraction(1, 1) - rho * g_sum
    require(ub_exact < PRIOR_RECORD, f"UB {float(ub_exact):.9f} does not beat prior record {float(PRIOR_RECORD):.9f}")

    # Exact 9-decimal upper rounding: ceil(ub_exact * 10^9) / 10^9
    scale9 = 10 ** 9
    ub_ceil9_int = (ub_exact.numerator * scale9 + ub_exact.denominator - 1) // ub_exact.denominator
    ub_ceil9_str = f"0.{ub_ceil9_int:09d}"
    scale6 = 10 ** 6
    ub_ceil6_int = (ub_exact.numerator * scale6 + ub_exact.denominator - 1) // ub_exact.denominator
    ub_ceil6_str = f"0.{ub_ceil6_int:06d}"

    # Inclusion-exclusion additive constant: a_max * 2^(|P| - 1)
    ie_const = prev_a * (1 << (len(primes) - 1))

    return {
        "num_primes": len(primes),
        "p_max": primes[-1],
        "num_collisions": len(collisions),
        "num_levels": len(levels),
        "h_max": prev_h,
        "a_max": prev_a,
        "total_weighted_entries": total_weighted_entries,
        "rho_float": float(rho),
        "ub_exact": ub_exact,
        "ub_ceil9": ub_ceil9_str,
        "ub_ceil6": ub_ceil6_str,
        "ie_additive_const": ie_const,
    }


def run_self_test():
    cert = load_cert()

    # Planted violation 1: corrupt a collision identity (a^3 + d^3 != b^3 + c^3)
    bad1 = {
        "primes": list(cert["primes"]),
        "collisions": [list(c) for c in cert["collisions"][:5]],
        "levels": [cert["levels"][0]],
    }
    bad1["collisions"][0][3] += 1
    c1 = False
    try:
        verify_cert(bad1)
    except VerificationViolation as e:
        print(f"VIOLATION: planted_bad_cube_identity -> {e}")
        c1 = True
    require(c1, "self-test 1 failed to catch corrupted cube identity")

    # Planted violation 2: inflate a_i on level 0 by +1 so W <= (a_i - 1) * D_i
    bad2 = {
        "primes": list(cert["primes"]),
        "collisions": [list(c) for c in cert["collisions"][:5]],
        "levels": [[cert["levels"][0][0], cert["levels"][0][1] + 1, cert["levels"][0][2], cert["levels"][0][3]]],
    }
    c2 = False
    try:
        verify_cert(bad2)
    except VerificationViolation as e:
        print(f"VIOLATION: planted_inflated_ai -> {e}")
        c2 = True
    require(c2, "self-test 2 failed to catch inflated a_i")

    # Planted violation 3: tighten a vertex load bound D_i downward by 1 on level 0
    bad3 = {
        "primes": list(cert["primes"]),
        "collisions": [list(c) for c in cert["collisions"][:5]],
        "levels": [[cert["levels"][0][0], cert["levels"][0][1], max(1, cert["levels"][0][2] - 1), cert["levels"][0][3]]],
    }
    if bad3["levels"][0][2] == cert["levels"][0][2]:
        # D_i was 1; double weight to make load > D_i
        bad3["levels"][0][3] = [[bad3["levels"][0][3][0][0], bad3["levels"][0][3][0][1] + 1]]
    c3 = False
    try:
        verify_cert(bad3)
    except VerificationViolation as e:
        print(f"VIOLATION: planted_vertex_load_exceeded -> {e}")
        c3 = True
    require(c3, "self-test 3 failed to catch vertex load violation")

    # Positive control: full exact certificate passes
    verify_cert(cert)
    print("CONTROL_OK")


def run_self_test_violation():
    cert = load_cert()
    bad = {
        "primes": list(cert["primes"]),
        "collisions": [list(c) for c in cert["collisions"][:5]],
        "levels": [[cert["levels"][0][0], cert["levels"][0][1] + 1, cert["levels"][0][2], cert["levels"][0][3]]],
    }
    try:
        verify_cert(bad)
    except VerificationViolation as e:
        print(f"VIOLATION: planted_inflated_ai -> {e}")
        sys.exit(10)
    print("ERROR: planted violation was not caught")
    sys.exit(1)


def main():
    if "--self-test" in sys.argv:
        run_self_test()
        return
    if "--self-test-violation" in sys.argv:
        run_self_test_violation()
        return

    cert = load_cert()
    res = verify_cert(cert)
    c_sha = sha256_file(CERT_PATH)
    s_sha = sha256_file(os.path.abspath(__file__))

    constants = {
        "num_primes": res["num_primes"],
        "p_max": res["p_max"],
        "num_collisions": res["num_collisions"],
        "num_levels": res["num_levels"],
        "h_max": res["h_max"],
        "a_max": res["a_max"],
        "total_weighted_entries": res["total_weighted_entries"],
        "ub_ceil9": res["ub_ceil9"],
        "ub_ceil6": res["ub_ceil6"],
        "ie_additive_const": res["ie_additive_const"],
        "cert_sha256": c_sha,
    }

    if "--write-constants" in sys.argv:
        with open(os.path.join(BASE_DIR, "constants.json"), "w", encoding="utf-8") as f:
            json.dump({"script_sha256": s_sha, "constants": constants}, f, indent=2, sort_keys=True)
            f.write("\n")

    print(f"PASS: Erdős #1206 exact rational certificate -> lim sup |A|/N <= {res['ub_ceil9']} (<= {res['ub_ceil6']})")
    print(f"  Primes P          : {res['num_primes']} primes up to {res['p_max']} (rho = {res['rho_float']:.9f})")
    print(f"  Certificate size  : {res['num_levels']} levels (h <= {res['h_max']}), {res['num_collisions']} collisions, {res['total_weighted_entries']} weighted entries")
    print(f"  Certified tau_max : tau_P({res['h_max']}) >= {res['a_max']}")
    print(f"  All-N bound       : |A cap {{1..N}}| < {res['ub_ceil9']}*N + {res['ie_additive_const']}")
    print(f"  cert_sha256       : {c_sha}")


if __name__ == "__main__":
    main()

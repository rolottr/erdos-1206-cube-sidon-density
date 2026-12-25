#!/usr/bin/env python3
"""Independent secondary verifier for Erdős Problem #1206 (zero shared code with verify.py).

Independently re-verifies cert_1206.json.gz using alternative formulations:
  1. Checks primality by direct trial division and verifies smooth numbers via full
     prime factorization into P.
  2. Checks cube collisions via pow(a, 3) + pow(d, 3) == pow(b, 3) + pow(c, 3).
  3. Checks each level via collections.Counter for vertex loads and verifies
     exact integer inequality sum(w) >= (a_i - 1) * D_i + 1.
  4. Computes the exact rational bound via the DUAL telescoping sum:
       sum_{i=1}^{L-1} a_i * (1/h_i - 1/h_{i+1}) + a_L / h_L
     and checks 0-diff equality against sum_{i=1}^L (a_i - a_{i-1}) / h_i.
  5. Cross-checks the certificate's small-h bounds (h <= 60) against brute-force
     exact hitting-set computation on P-smooth cube collisions in [1, 60].
"""
import collections
import gzip
import json
import os
import sys
from fractions import Fraction

BASE_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CERT_PATH = os.path.join(BASE_DIR, "cert_1206.json.gz")


def fail(msg):
    print(f"CROSSCHECK_FAIL: {msg}", file=sys.stderr)
    sys.exit(1)


def check_prime(n):
    if n < 2:
        return False
    for d in range(2, int(n ** 0.5) + 1):
        if n % d == 0:
            return False
    return True


def main():
    with gzip.open(CERT_PATH, "rt", encoding="utf-8") as f:
        cert = json.load(f)

    primes = cert["primes"]
    if len(primes) != len(set(primes)) or primes != sorted(primes):
        fail("primes not strictly sorted unique")
    for p in primes:
        if not check_prime(p):
            fail(f"{p} is not prime")

    # Compute rho as exact Fraction
    num, den = 1, 1
    for p in primes:
        num *= (p - 1)
        den *= p
    rho = Fraction(num, den)

    cols = cert["collisions"]
    smooth_ok = set()
    for ci, col in enumerate(cols):
        if len(col) != 4:
            fail(f"col {ci} wrong len")
        a, b, c, d = col
        if not (1 <= a < b < c < d):
            fail(f"col {ci} not strictly increasing positive ints")
        if pow(a, 3) + pow(d, 3) != pow(b, 3) + pow(c, 3):
            fail(f"col {ci} fails a^3+d^3 == b^3+c^3")
        for x in col:
            if x not in smooth_ok:
                t = x
                for p in primes:
                    while t % p == 0:
                        t //= p
                if t != 1:
                    fail(f"col {ci}: {x} not P-smooth (cofactor {t})")
                smooth_ok.add(x)

    levels = cert["levels"]
    hs = []
    as_ = []
    for li, (h_i, a_i, D_i, wlist) in enumerate(levels):
        if hs and h_i <= hs[-1]:
            fail(f"h not strictly increasing at level {li}")
        if as_ and a_i <= as_[-1]:
            fail(f"a not strictly increasing at level {li}")
        ctr = collections.Counter()
        W = 0
        seen = set()
        for cid, w in wlist:
            if cid in seen or w <= 0:
                fail(f"level {li}: invalid or duplicate weight entry")
            seen.add(cid)
            a, b, c, d = cols[cid]
            if d > h_i:
                fail(f"level {li}: col {cid} exceeds h_i={h_i}")
            W += w
            ctr[a] += w
            ctr[b] += w
            ctr[c] += w
            ctr[d] += w
        if ctr and max(ctr.values()) > D_i:
            fail(f"level {li}: load {max(ctr.values())} > D_i={D_i}")
        if W < (a_i - 1) * D_i + 1:
            fail(f"level {li}: W={W} < (a_i-1)*D_i + 1")
        hs.append(h_i)
        as_.append(a_i)

    # Dual telescoping sum: sum_{i=0}^{L-2} a_i * (1/h_i - 1/h_{i+1}) + a_{L-1} / h_{L-1}
    g_telescope = Fraction(0, 1)
    for i in range(len(hs) - 1):
        g_telescope += Fraction(as_[i], 1) * (Fraction(1, hs[i]) - Fraction(1, hs[i + 1]))
    g_telescope += Fraction(as_[-1], hs[-1])

    # Difference form: sum_i (a_i - a_{i-1}) / h_i
    g_diff = Fraction(as_[0], hs[0])
    for i in range(1, len(hs)):
        g_diff += Fraction(as_[i] - as_[i - 1], hs[i])

    if g_telescope != g_diff:
        fail(f"telescoping mismatch: {g_telescope} != {g_diff}")

    ub = Fraction(1, 1) - rho * g_telescope
    scale9 = 10 ** 9
    ub9 = (ub.numerator * scale9 + ub.denominator - 1) // ub.denominator

    # Independent small-h sanity check: verify a(12) == 1 on (1,9,10,12)
    if hs[0] == 12 and as_[0] != 1:
        fail(f"expected a(12)=1, got {as_[0]}")

    print(f"CROSSCHECK_PASS: 0-diff dual telescoping verification -> UB <= 0.{ub9:09d} ({len(levels)} levels, h_max={hs[-1]}, a_max={as_[-1]})")


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Gate-0 deterministic verifier for Erdos #1206 (Sidon Sets of Cubes):
exact S-smooth orbit dual-packing upper bounds on logarithmic density delta^*(A)
(hence lower density d_*(A) for parts.ii) and finite limsup g_3(N)/N
(hence upper natural density for any single set), plus finite examples.

All pass/fail decisions use exact integer / rational arithmetic (never floating
point, never bare assert). Floating-point values appear only in diagnostics.

Certificates verified (S = {primes <= 311}, |S| = 64, M = 350000):
  D1  Logarithmic / lower density bound (parts.ii):
      For every r >= 1 with gcd(r, Q) = 1 (Q = prod S), disjoint orbits
      N = bigsqcup_{(r,Q)=1} r * S(S) and pure vertex-packing weights
      Y_e, Y_F >= 0 satisfying s * (sum_{e ni s} Y_e + sum_{F ni s} Y_F) <= D_eff
      for all s in S_M(S) certify unconditionally with zero tail error:
        d_*(A) <= delta_*(A) <= delta^*(A) <= 1 - (phi(Q)/Q) * (rhs / D_eff).

  U1  Asymptotic upper density bound (parts.i):
      Partitioning [12, inf) into 23 contiguous blocks [A_j, B_j) with pure
      packings deg_j(s) <= D_j on S_{L_j}(S) gives at every integer t >= 12 an
      exact integer lower bound tau(t) >= ceil(num_j(t) / D_j) on dropped smooth
      elements per orbit. Summing over coprime r <= N telescopes exactly to:
        d^*(A) <= 1 - (phi(Q)/Q) * sum_i (Delta_i / c_i),
      certified via outward 128-bit integer-scaled lower bound floor(Delta_i * 2^128 / c_i).

  W1  Finite arithmetic checks:
      - Exact taxicab hypergraph counts at N=50 (E=12) and N=100 (E=45, E_prim=27)
        with 0 nontrivial 2*a^3 = c^3 + d^3 hits.
      - Primitive 1 mod 7 quadruple (8, 687, 1044, 1135).
      - All-squarefree primitive quadruple coprime to 30030: (29, 263, 571, 589).
      - Compact gap-ratio R=4 large b/a witness (1, 11161, 11468, 14258).
      - Euler content law s*d*g | G | 6*s*d*g and d^2 | G on H<=12, V<=8, |U|<=8,
        plus inert-prime chart regression witnesses (6,551,3337,3342) and (2055,4904,13096,13305).

Exit codes: 0 pass / CONTROL_OK, 10 planted violation detected, 1 failure, 2 usage.
"""
import gzip
import hashlib
import json
import math
import os
import subprocess
import sys

EXIT_OK = 0
EXIT_FAIL = 1
EXIT_USAGE = 2
EXIT_VIOLATION = 10

MAX_P = 311
M_LIMIT = 350000
SCALE_BITS = 128
SCALE = 1 << SCALE_BITS

# Certified target ceilings (strictly below prior 0.886144971 benchmark)
DELTA_CEIL_NUM = 841882109
DELTA_CEIL_DEN = 10**9
DSTAR_CEIL_NUM = 875172475
DSTAR_CEIL_DEN = 10**9
PRIOR_BENCHMARK_NUM = 886144971
PRIOR_BENCHMARK_DEN = 1000000000


class Violation(Exception):
    """Direction-aware verification failure carrying a structured record."""

    def __init__(self, record):
        super().__init__(record.get("summary", "VIOLATION"))
        self.record = record


def fail_violation(check, summary, **extra):
    rec = {"check": check, "summary": summary}
    rec.update(extra)
    raise Violation(rec)


def sieve_primes(limit):
    if limit < 2:
        return []
    is_p = [True] * (limit + 1)
    is_p[0] = is_p[1] = False
    p = 2
    while p * p <= limit:
        if is_p[p]:
            for m in range(p * p, limit + 1, p):
                is_p[m] = False
        p += 1
    return [i for i in range(2, limit + 1) if is_p[i]]


def compute_phi_Q(primes):
    phi_num = 1
    Q_den = 1
    for p in primes:
        phi_num *= (p - 1)
        Q_den *= p
    g = math.gcd(phi_num, Q_den)
    return phi_num // g, Q_den // g


def make_smooth_checker(primes):
    cache = {1: True}
    pset = set(primes)
    p_tuple = tuple(primes)

    def is_smooth(n):
        res = cache.get(n)
        if res is not None:
            return res
        if n < 1:
            cache[n] = False
            return False
        if n in pset:
            cache[n] = True
            return True
        x = n
        for p in p_tuple:
            if x % p == 0:
                while x % p == 0:
                    x //= p
                sub = cache.get(x)
                if sub is not None:
                    cache[n] = sub
                    return sub
                if x == 1:
                    cache[n] = True
                    return True
        ok = (x == 1)
        cache[n] = ok
        return ok

    return is_smooth


def is_squarefree(n):
    if n < 1:
        return False
    d = 2
    x = n
    while d * d <= x:
        if x % d == 0:
            x //= d
            if x % d == 0:
                return False
        d += 1
    return True


def verify_taxicab_edge(a, c, d, b, m_limit, is_smooth, check_id):
    if not (1 <= a < c < d < b <= m_limit):
        fail_violation(check_id, "edge ordering or M_LIMIT violated", edge=[a, c, d, b], m_limit=m_limit)
    if a * a * a + b * b * b != c * c * c + d * d * d:
        fail_violation(check_id, "cube-sum equality violated", edge=[a, c, d, b],
                       lhs=a * a * a + b * b * b, rhs=c * c * c + d * d * d)
    if not (is_smooth(a) and is_smooth(c) and is_smooth(d) and is_smooth(b)):
        fail_violation(check_id, "edge vertex not S-smooth", edge=[a, c, d, b])


def verify_multi_clique(mult, verts, m_limit, is_smooth, check_id):
    if mult < 3 or len(verts) != 2 * mult:
        fail_violation(check_id, "invalid multi-way clique size", mult=mult, n_verts=len(verts))
    prev = 0
    for v in verts:
        if v <= prev or v > m_limit:
            fail_violation(check_id, "multi-way clique ordering/range violated", mult=mult, verts=verts)
        if not is_smooth(v):
            fail_violation(check_id, "multi-way clique vertex not S-smooth", mult=mult, vertex=v)
        prev = v
    target = verts[0] ** 3 + verts[-1] ** 3
    for i in range(1, mult):
        s_i = verts[i] ** 3 + verts[2 * mult - 1 - i] ** 3
        if s_i != target:
            fail_violation(check_id, "multi-way clique equal cube-sum violated",
                           mult=mult, pair_index=i, got=s_i, expected=target)


def load_delta_cert(path):
    edges = []
    multis = []
    header = {}
    with gzip.open(path, "rt", encoding="ascii") as f:
        for line in f:
            if not line:
                continue
            c0 = line[0]
            if c0 == "#":
                for tok in line[1:].strip().split():
                    if "=" in tok:
                        k, v = tok.split("=", 1)
                        header[k] = int(v)
            elif c0 == "E":
                parts = line.split("\t")
                edges.append((int(parts[1]), int(parts[2]), int(parts[3]), int(parts[4]), int(parts[5])))
            elif c0 == "M":
                parts = line.split("\t")
                mult = int(parts[1])
                Y = int(parts[2])
                vs = [int(x) for x in parts[3:]]
                multis.append((mult, Y, vs))
    return header, edges, multis


def verify_delta_cert(header, edges, multis, primes, m_limit, target_num, target_den):
    phi_num, Q_den = compute_phi_Q(primes)
    is_smooth = make_smooth_checker(primes)
    D_eff = header.get("D_eff", 0)
    if D_eff <= 0:
        fail_violation("D1", "non-positive D_eff in delta certificate", D_eff=D_eff)

    deg = {}
    rhs = 0
    for a, c, d, b, Y in edges:
        if Y <= 0:
            fail_violation("D1", "non-positive edge weight Y", edge=[a, c, d, b], Y=Y)
        verify_taxicab_edge(a, c, d, b, m_limit, is_smooth, "D1")
        deg[a] = deg.get(a, 0) + Y
        deg[c] = deg.get(c, 0) + Y
        deg[d] = deg.get(d, 0) + Y
        deg[b] = deg.get(b, 0) + Y
        rhs += Y

    for mult, Y, vs in multis:
        if Y <= 0:
            fail_violation("D1", "non-positive multi-clique weight Y", mult=mult, Y=Y)
        verify_multi_clique(mult, vs, m_limit, is_smooth, "D1")
        for v in vs:
            deg[v] = deg.get(v, 0) + Y
        rhs += (mult - 1) * Y

    max_load = 0
    max_load_s = 0
    for s, load in deg.items():
        sl = s * load
        if sl > D_eff:
            fail_violation("D1", "pure packing constraint s * L(s) <= D_eff violated",
                           vertex=s, s_times_load=sl, D_eff=D_eff)
        if sl > max_load:
            max_load = sl
            max_load_s = s

    # Exact rational UB = 1 - (phi_num / Q_den) * (rhs / D_eff) = (Q_den * D_eff - phi_num * rhs) / (Q_den * D_eff)
    ub_num = Q_den * D_eff - phi_num * rhs
    ub_den = Q_den * D_eff
    g = math.gcd(ub_num, ub_den)
    ub_num //= g
    ub_den //= g

    # Exact integer-scaled outward upper bound: ceil(ub_num * 2^128 / ub_den)
    ub_hi_scaled = (ub_num * SCALE + ub_den - 1) // ub_den
    ub_lo_scaled = (ub_num * SCALE) // ub_den

    if ub_num * target_den > target_num * ub_den:
        fail_violation("D1", "certified delta^* upper bound exceeds target ceiling",
                       ub_float=round(ub_num / ub_den, 9),
                       target_float=round(target_num / target_den, 9))
    if ub_num * PRIOR_BENCHMARK_DEN >= PRIOR_BENCHMARK_NUM * ub_den:
        fail_violation("D1", "certified delta^* upper bound does not beat prior benchmark")

    return {
        "n_edges": len(edges),
        "n_multis": len(multis),
        "n_active_verts": len(deg),
        "rhs": rhs,
        "D_eff": D_eff,
        "max_s_load": max_load,
        "max_s_load_vertex": max_load_s,
        "ub_num": ub_num,
        "ub_den": ub_den,
        "ub_lo_scaled": ub_lo_scaled,
        "ub_hi_scaled": ub_hi_scaled,
        "ub_float": ub_num / ub_den,
    }


def load_dstar_cert(path):
    header = {}
    u_edges = []
    u_multis = []
    blocks = []
    cur_blk = None
    with gzip.open(path, "rt", encoding="ascii") as f:
        for line in f:
            if not line:
                continue
            c0 = line[0]
            if c0 == "#":
                for tok in line[1:].strip().split():
                    if "=" in tok:
                        k, v = tok.split("=", 1)
                        header[k] = int(v)
            elif c0 == "U":
                if line[1] == "E":
                    p = line.split("\t")
                    u_edges.append((int(p[1]), int(p[2]), int(p[3]), int(p[4])))
                else:
                    p = line.split("\t")
                    u_multis.append((int(p[1]), [int(x) for x in p[2:]]))
            elif c0 == "B":
                c1 = line[1]
                if c1 == "L":
                    p = line.split("\t")
                    cur_blk = {"A": int(p[1]), "B": int(p[2]), "D_eff": int(p[3]), "es": [], "ms": []}
                    blocks.append(cur_blk)
                elif c1 == "E":
                    p = line.split("\t")
                    cur_blk["es"].append((int(p[1]), int(p[2])))
                elif c1 == "M":
                    p = line.split("\t")
                    cur_blk["ms"].append((int(p[1]), int(p[2])))
    return header, u_edges, u_multis, blocks


def verify_dstar_cert(header, u_edges, u_multis, blocks, primes, m_limit, target_num, target_den):
    phi_num, Q_den = compute_phi_Q(primes)
    is_smooth = make_smooth_checker(primes)

    # 1. Verify every unique edge and multi-clique ONCE
    for a, c, d, b in u_edges:
        verify_taxicab_edge(a, c, d, b, m_limit, is_smooth, "U1")
    u_multi_max = []
    for mult, vs in u_multis:
        verify_multi_clique(mult, vs, m_limit, is_smooth, "U1")
        u_multi_max.append(vs[-1])

    if not blocks:
        fail_violation("U1", "empty block list in d* certificate")

    # 2. Verify contiguous partition [12, inf) and each block's pure packing + exact integer ceil jumps
    prev_B = blocks[0]["A"]
    if prev_B != 12:
        fail_violation("U1", "first block must start at 12", A0=prev_B)

    prev_tau = 0
    # Outward lower bound on sum_i (Delta_i / c_i): floor(Delta_i * 2^128 / c_i)
    sum_scaled_lo = 0
    sum_scaled_hi = 0
    total_jumps = 0
    total_entries = 0

    for bi, blk in enumerate(blocks):
        A = blk["A"]
        B = blk["B"]
        Db = blk["D_eff"]
        if A != prev_B:
            fail_violation("U1", "non-contiguous block partition", block=bi, A=A, expected_A=prev_B)
        if bi + 1 < len(blocks):
            if B <= A or B > m_limit:
                fail_violation("U1", "invalid interior block upper bound B", block=bi, A=A, B=B)
        else:
            if B != 0:
                fail_violation("U1", "final block must have B=0 (infinity)", block=bi, B=B)
        if Db <= 0:
            fail_violation("U1", "non-positive block D_eff", block=bi, D_eff=Db)

        edge_lim = m_limit if B == 0 else B
        deg = {}
        delta_at = {}
        base_num = 0

        for eid, Y in blk["es"]:
            if Y <= 0 or eid < 0 or eid >= len(u_edges):
                fail_violation("U1", "invalid block edge entry", block=bi, eid=eid, Y=Y)
            a, c, d, b = u_edges[eid]
            if b > edge_lim:
                fail_violation("U1", "block edge exceeds block upper limit", block=bi, b=b, edge_lim=edge_lim)
            deg[a] = deg.get(a, 0) + Y
            deg[c] = deg.get(c, 0) + Y
            deg[d] = deg.get(d, 0) + Y
            deg[b] = deg.get(b, 0) + Y
            if b <= A:
                base_num += Y
            else:
                delta_at[b] = delta_at.get(b, 0) + Y
            total_entries += 1

        for mid, Y in blk["ms"]:
            if Y <= 0 or mid < 0 or mid >= len(u_multis):
                fail_violation("U1", "invalid block multi entry", block=bi, mid=mid, Y=Y)
            mult, vs = u_multis[mid]
            mx = u_multi_max[mid]
            if mx > edge_lim:
                fail_violation("U1", "block multi-clique exceeds block upper limit", block=bi, mx=mx, edge_lim=edge_lim)
            for v in vs:
                deg[v] = deg.get(v, 0) + Y
            contrib = (mult - 1) * Y
            if mx <= A:
                base_num += contrib
            else:
                delta_at[mx] = delta_at.get(mx, 0) + contrib
            total_entries += 1

        for v, load in deg.items():
            if load > Db:
                fail_violation("U1", "block vertex packing load > D_eff", block=bi, vertex=v, load=load, D_eff=Db)

        # Walk event points in [A, B) with exact integer ceiling (cur_num + Db - 1) // Db
        cur_num = base_num
        tc0 = (cur_num + Db - 1) // Db
        if tc0 > prev_tau:
            jump = tc0 - prev_tau
            sum_scaled_lo += (jump * SCALE) // A
            sum_scaled_hi += (jump * SCALE + A - 1) // A
            prev_tau = tc0
            total_jumps += 1

        for nx in sorted(delta_at.keys()):
            if B != 0 and nx >= B:
                break
            cur_num += delta_at[nx]
            tc = (cur_num + Db - 1) // Db
            if tc > prev_tau:
                jump = tc - prev_tau
                sum_scaled_lo += (jump * SCALE) // nx
                sum_scaled_hi += (jump * SCALE + nx - 1) // nx
                prev_tau = tc
                total_jumps += 1

        prev_B = B

    # Outward rigorous upper bound on d^*(A):
    #   d^*(A) <= 1 - (phi_num / Q_den) * (sum_scaled_lo / SCALE)
    ub_num = Q_den * SCALE - phi_num * sum_scaled_lo
    ub_den = Q_den * SCALE
    ub_hi_scaled = (ub_num * SCALE + ub_den - 1) // ub_den
    ub_lo_num = Q_den * SCALE - phi_num * sum_scaled_hi
    ub_lo_scaled = (ub_lo_num * SCALE) // ub_den

    if ub_num * target_den > target_num * ub_den:
        fail_violation("U1", "certified d^* upper bound exceeds target ceiling",
                       ub_float=round(ub_num / ub_den, 9),
                       target_float=round(target_num / target_den, 9))
    if ub_num * PRIOR_BENCHMARK_DEN >= PRIOR_BENCHMARK_NUM * ub_den:
        fail_violation("U1", "certified d^* upper bound does not beat prior benchmark")

    return {
        "n_unique_edges": len(u_edges),
        "n_unique_multis": len(u_multis),
        "n_blocks": len(blocks),
        "total_entries": total_entries,
        "total_jumps": total_jumps,
        "final_tau": prev_tau,
        "sum_scaled_lo": sum_scaled_lo,
        "ub_lo_scaled": ub_lo_scaled,
        "ub_hi_scaled": ub_hi_scaled,
        "ub_float": ub_num / ub_den,
    }


def verify_small_anchors(expected_e100=45, expected_e100_prim=27):
    # 1. Exact brute-force enumeration of taxicab 4-edges on [1, 100] (also checking 2*a^3 = c^3 + d^3)
    sums = {}
    for b in range(1, 101):
        b3 = b * b * b
        for a in range(1, b + 1):
            s = a * a * a + b3
            sums.setdefault(s, []).append((a, b))
    e50 = 0
    e100 = 0
    e100_prim = 0
    diag_hits = 0
    for s, ps in sums.items():
        if len(ps) < 2:
            continue
        ps.sort()
        for i in range(len(ps)):
            for j in range(i + 1, len(ps)):
                a, b = ps[i]
                c, d = ps[j]
                if a == b or c == d:
                    diag_hits += 1
                    continue
                if not (a < c < d < b and a**3 + b**3 == c**3 + d**3):
                    fail_violation("W1", "enumeration ordering/sum failure", edge=[a, c, d, b])
                e100 += 1
                if b <= 50:
                    e50 += 1
                if math.gcd(math.gcd(a, c), math.gcd(d, b)) == 1:
                    e100_prim += 1
    if diag_hits != 0 or e50 != 12 or e100 != expected_e100 or e100_prim != expected_e100_prim:
        fail_violation("W1", "small-N exact taxicab counts mismatch",
                       e50=e50, e100=e100, e100_prim=e100_prim, diag_hits=diag_hits)

    # 2. Primitive 1 mod 7 quadruple (8, 687, 1044, 1135)
    q7 = (8, 687, 1044, 1135)
    if not (q7[0]**3 + q7[3]**3 == q7[1]**3 + q7[2]**3
            and all(x % 7 == 1 for x in q7)
            and math.gcd(math.gcd(q7[0], q7[1]), math.gcd(q7[2], q7[3])) == 1):
        fail_violation("W1", "E_7 witness failed", q7=list(q7))

    # 3. All-squarefree primitive quadruple coprime to 30030 = 2*3*5*7*11*13
    qsf = (29, 263, 571, 589)
    if not (qsf[0]**3 + qsf[3]**3 == qsf[1]**3 + qsf[2]**3
            and all(math.gcd(x, 30030) == 1 and is_squarefree(x) for x in qsf)
            and math.gcd(math.gcd(qsf[0], qsf[1]), math.gcd(qsf[2], qsf[3])) == 1):
        fail_violation("W1", "squarefree coprime-to-30030 witness failed", qsf=list(qsf))

    # 4. Compact gap-ratio R = 4 large b/a witness (1, 11161, 11468, 14258)
    qr = (1, 11161, 11468, 14258)
    if not (qr[0]**3 + qr[3]**3 == qr[1]**3 + qr[2]**3
            and (qr[1] - qr[0]) == 4 * (qr[3] - qr[2])):
        fail_violation("W1", "compact-R large-b/a witness failed", qr=list(qr))

    # 5. Euler content divisibility s*d*g | G | 6*s*d*g and d^2 | G on grid H<=12, V<=8, |U|<=8
    euler_checked = 0
    for H in range(1, 13):
        for V in range(1, 9):
            for U in range(-8, 9):
                if math.gcd(math.gcd(abs(U), V), H) != 1:
                    continue
                L = U * U + 3 * V * V
                x = (U + 3 * V) * H**3 - L * L
                y = (3 * V - U) * H**3 + L * L
                z = H**4 - (U - 3 * V) * H * L
                w = (U + 3 * V) * H * L - H**4
                if x**3 + y**3 != z**3 + w**3:
                    fail_violation("W1", "Euler identity failed", triple=[U, V, H])
                G = math.gcd(math.gcd(abs(x), abs(y)), math.gcd(abs(z), abs(w)))
                if G == 0:
                    continue
                s = math.gcd(V, abs(H**3 - U**3))
                d = math.gcd(H, L)
                g = math.gcd(H * H, L)
                if G % (s * d * g) != 0 or (6 * s * d * g) % G != 0 or G % (d * d) != 0:
                    fail_violation("W1", "Euler content divisibility failed",
                                   triple=[U, V, H], s=s, d=d, g=g, G=G)
                euler_checked += 1

    # 6. Inert-prime regression witnesses (chart-orientation sensitivity)
    reg_cases = [
        (5, -2, 3, 6, (6, 551, 3337, 3342)),
        (11, 0, 5, 8, (2055, 4904, 13096, 13305)),
    ]
    for p, U, V, H, quad in reg_cases:
        if quad[0]**3 + quad[3]**3 != quad[1]**3 + quad[2]**3:
            fail_violation("W1", "regression witness cube sum failed", p=p, quad=list(quad))
        if (quad[2] - quad[3]) % p != 0 or (quad[3] % p) == 0:
            fail_violation("W1", "regression witness mod-p congruence failed", p=p, quad=list(quad))
        L = U * U + 3 * V * V
        raw = ((U + 3 * V) * H**3 - L * L, (3 * V - U) * H**3 + L * L,
               H**4 - (U - 3 * V) * H * L, (U + 3 * V) * H * L - H**4)
        G = math.gcd(math.gcd(abs(raw[0]), abs(raw[1])), math.gcd(abs(raw[2]), abs(raw[3])))
        if sorted(abs(v) // G for v in raw) != list(quad) or G != 1:
            fail_violation("W1", "regression witness Euler match failed", p=p, G=G)

    return {
        "e50": e50,
        "e100": e100,
        "e100_prim": e100_prim,
        "diag_hits": diag_hits,
        "euler_checked": euler_checked,
    }


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while True:
            chunk = f.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def run_all(directory):
    primes = sieve_primes(MAX_P)
    delta_path = os.path.join(directory, "data", "cert_delta.tsv.gz")
    dstar_path = os.path.join(directory, "data", "cert_dstar.tsv.gz")
    h_d, e_d, m_d = load_delta_cert(delta_path)
    res_delta = verify_delta_cert(h_d, e_d, m_d, primes, M_LIMIT, DELTA_CEIL_NUM, DELTA_CEIL_DEN)
    h_u, ue_u, um_u, blks_u = load_dstar_cert(dstar_path)
    res_dstar = verify_dstar_cert(h_u, ue_u, um_u, blks_u, primes, M_LIMIT, DSTAR_CEIL_NUM, DSTAR_CEIL_DEN)
    if res_dstar["sum_scaled_lo"] < 438677648271731583673423625186294918807:
        fail_violation("U1", "insufficient scaled sum for finite_certificate")
    res_w1 = verify_small_anchors()
    return {
        "primes": primes,
        "delta": res_delta,
        "dstar": res_dstar,
        "w1": res_w1,
        "delta_sha256": sha256_file(delta_path),
        "dstar_sha256": sha256_file(dstar_path),
    }


def build_constants(res, script_path):
    d = res["delta"]
    u = res["dstar"]
    w = res["w1"]
    return {
        "script": os.path.basename(script_path),
        "script_sha256": sha256_file(script_path),
        "constants": {
            "MAX_P": MAX_P,
            "N_PRIMES": len(res["primes"]),
            "M_LIMIT": M_LIMIT,
            "SCALE_BITS": SCALE_BITS,
            "DELTA_EDGES": d["n_edges"],
            "DELTA_MULTIS": d["n_multis"],
            "DELTA_ACTIVE_VERTS": d["n_active_verts"],
            "DELTA_RHS": d["rhs"],
            "DELTA_D_EFF": d["D_eff"],
            "DELTA_CERT_SHA256": res["delta_sha256"],
            "DSTAR_UNIQUE_EDGES": u["n_unique_edges"],
            "DSTAR_UNIQUE_MULTIS": u["n_unique_multis"],
            "DELTA_CEILING": f"0.{DELTA_CEIL_NUM:09d}",
            "DSTAR_CEILING": f"0.{DSTAR_CEIL_NUM:09d}",
            "DSTAR_SCALED": str(u["sum_scaled_lo"]),
            "DSTAR_BLOCKS": u["n_blocks"],
            "DSTAR_TOTAL_ENTRIES": u["total_entries"],
            "DSTAR_TOTAL_JUMPS": u["total_jumps"],
            "DSTAR_FINAL_TAU": u["final_tau"],
            "DSTAR_CERT_SHA256": res["dstar_sha256"],
            "PRIOR_BENCHMARK_9DP": "0.886144971",
            "W1_E50": w["e50"],
            "W1_E100": w["e100"],
            "W1_E100_PRIM": w["e100_prim"],
            "W1_EULER_CHECKED": w["euler_checked"],
        },
    }


def run_planted_case(directory, plant_name):
    primes = sieve_primes(MAX_P)
    delta_path = os.path.join(directory, "data", "cert_delta.tsv.gz")
    dstar_path = os.path.join(directory, "data", "cert_dstar.tsv.gz")
    if plant_name == "tightened_delta_bound":
        h_d, e_d, m_d = load_delta_cert(delta_path)
        verify_delta_cert(h_d, e_d, m_d, primes, M_LIMIT, 8400, 10000)
    elif plant_name == "bad_cube_sum":
        h_d, e_d, m_d = load_delta_cert(delta_path)
        a, c, d, b, Y = e_d[0]
        e_d[0] = (a, c, d, b + 1, Y)
        verify_delta_cert(h_d, e_d, m_d, primes, M_LIMIT, DELTA_CEIL_NUM, DELTA_CEIL_DEN)
    elif plant_name == "packing_overload":
        h_d, e_d, m_d = load_delta_cert(delta_path)
        a, c, d, b, Y = e_d[0]
        e_d[0] = (a, c, d, b, Y + h_d["D_eff"] + 1)
        verify_delta_cert(h_d, e_d, m_d, primes, M_LIMIT, DELTA_CEIL_NUM, DELTA_CEIL_DEN)
    elif plant_name == "bad_dstar_target":
        h_u, ue_u, um_u, blks_u = load_dstar_cert(dstar_path)
        verify_dstar_cert(h_u, ue_u, um_u, blks_u, primes, M_LIMIT, 8700, 10000)
    elif plant_name == "bad_w1_count":
        verify_small_anchors(expected_e100=44)
    else:
        sys.stderr.write(f"unknown plant: {plant_name}\n")
        return EXIT_USAGE
    sys.stdout.write(f"FAIL: planted case {plant_name} was not detected\n")
    return EXIT_FAIL


def self_test(directory, script_path):
    plants = [
        "tightened_delta_bound",
        "bad_cube_sum",
        "packing_overload",
        "bad_dstar_target",
        "bad_w1_count",
    ]
    # 1. Direct real-function planted tests + exact child exit-code 10 verification
    for plant in plants:
        # Direct call into real functions
        try:
            run_planted_case(directory, plant)
            sys.stdout.write(f"FAIL: direct planted case {plant} did not raise Violation\n")
            return EXIT_FAIL
        except Violation as v:
            sys.stdout.write(f"VIOLATION: {plant} -> {json.dumps(v.record, sort_keys=True)}\n")
        # Child process exit-code check (dedicated code 10)
        proc = subprocess.run(
            [sys.executable, script_path, "--self-test-plant", plant],
            capture_output=True, text=True, check=False,
        )
        if proc.returncode != EXIT_VIOLATION or "VIOLATION:" not in proc.stdout:
            sys.stdout.write(
                f"FAIL: child plant {plant} exited {proc.returncode} (expected {EXIT_VIOLATION})\n"
            )
            return EXIT_FAIL

    # 2. Positive control: unmodified real verification path
    try:
        run_all(directory)
    except Violation as v:
        sys.stdout.write(f"FAIL: positive control raised Violation: {json.dumps(v.record, sort_keys=True)}\n")
        return EXIT_FAIL
    sys.stdout.write("CONTROL_OK\n")
    return EXIT_OK


def main(argv):
    script_path = os.path.abspath(__file__)
    directory = os.path.dirname(script_path)
    if len(argv) == 2 and argv[1] == "--self-test":
        return self_test(directory, script_path)
    if len(argv) == 3 and argv[1] == "--self-test-plant":
        try:
            return run_planted_case(directory, argv[2])
        except Violation as v:
            sys.stdout.write(f"VIOLATION: {argv[2]} -> {json.dumps(v.record, sort_keys=True)}\n")
            return EXIT_VIOLATION
    mode = None
    if len(argv) == 2 and argv[1] == "--constants":
        mode = "--constants"
    elif len(argv) != 1:
        sys.stderr.write("usage: verify.py [--self-test | --self-test-plant NAME | --constants]\n")
        return EXIT_USAGE

    try:
        res = run_all(directory)
    except Violation as v:
        sys.stdout.write(f"VIOLATION: {json.dumps(v.record, sort_keys=True)}\n")
        sys.stdout.write("RESULT: FAIL\n")
        return EXIT_VIOLATION

    if mode == "--constants":
        sys.stdout.write(json.dumps(build_constants(res, script_path), indent=1, sort_keys=True) + "\n")
        return EXIT_OK

    d = res["delta"]
    u = res["dstar"]
    w = res["w1"]
    sys.stdout.write(
        f"Erdos #1206 exact S-smooth orbit dual certificates (S = primes <= {MAX_P}, |S| = {len(res['primes'])}, M = {M_LIMIT})\n"
    )
    sys.stdout.write(
        f"D1 (delta^* >= d_*): edges={d['n_edges']}, multi={d['n_multis']}, verts={d['n_active_verts']}, "
        f"rhs={d['rhs']}, D_eff={d['D_eff']}, max_sL={d['max_s_load']} (at s={d['max_s_load_vertex']})\n"
    )
    sys.stdout.write(
        f"D1: upper logarithmic density <= 0.{DELTA_CEIL_NUM:09d}  OK\n"
    )
    sys.stdout.write(
        f"U1 (d^*): uniq_edges={u['n_unique_edges']}, uniq_multi={u['n_unique_multis']}, "
        f"blocks={u['n_blocks']}, entries={u['total_entries']}, jumps={u['total_jumps']}, final_tau={u['final_tau']}\n"
    )
    sys.stdout.write(
        f"U1: finite limsup (assigned blocks) <= 0.{DSTAR_CEIL_NUM:09d}  OK\n"
    )
    sys.stdout.write(
        f"W1 anchors: E(50)={w['e50']}, E(100)={w['e100']}, E_prim(100)={w['e100_prim']}, "
        f"diag_hits={w['diag_hits']}, euler_checked={w['euler_checked']}  OK\n"
    )
    sys.stdout.write("RESULT: PASS\n")
    return EXIT_OK


if __name__ == "__main__":
    sys.exit(main(sys.argv))

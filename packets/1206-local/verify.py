"""Finite calibration for the local conic construction. No asymptotic inference."""
from hashlib import sha256
from math import gcd
from pathlib import Path
import json
import sys


def require(ok, label):
    if not ok:
        print("VIOLATION: " + label)
        raise SystemExit(10)


def parameters(m, h):
    v = 2*h*m + 1
    u = v + m
    K = 12*u**2*(u**6-v**6)
    S = v*K + 12*v*u**4 + u*K + 12*u**2*v**3
    e = 6*m*(2*h+1)*(S+1)
    D = (u+1)*(2*e+1)**2
    return v, u, K, e, D, 4*h*m*D


def raw(m, h, i, j):
    v, u, K, e, D, C = parameters(m, h)
    q, s = e*i+1, m*j
    z = v*(q*q-K*s*s-12*u**4*q*s)
    x = v*(q*q-K*s*s+12*u**4*q*s)
    y = u*(q*q+K*s*s-12*u*v**3*q*s)
    w = u*(q*q+K*s*s+12*u*v**3*q*s)
    require(0 < z < x < y < w, "root order")
    require(2*h*(w-z) <= z, "relative width")
    require(q*q*4*u*v == u*(x+z)+v*(y+w), "quadratic recovery")
    require(x-z == 24*v*u**4*q*s, "mixed recovery")
    return z, x, y, w


def validate(edge, m, r, h, N):
    z, x, y, w = edge
    require(N < z < x < y < w, "ordered above lower endpoint")
    require(h*w <= (h+1)*N, "upper endpoint")
    require(all((n-r) % m == 0 for n in edge), "common residue")
    require(z**3+w**3 == x**3+y**3, "unequal cube sums")


def count(m, r, h, n, extra):
    _, _, _, e, D, C = parameters(m, h)
    N = C*4**n + extra
    edges = set()
    for a in range(n+1):
        B = 2**a
        good = 0
        for i in range(B, 2*B):
            for j in range(1, B+1):
                if gcd(e*i+1, j) != 1:
                    continue
                good += 1
                f = raw(m, h, i, j)
                require(f[3] <= D*B**2, "height")
                for k in range(4**(n-a)):
                    t = m*(N//(m*f[0])+k+1) + r
                    edge = tuple(t*z for z in f)
                    validate(edge, m, r, h, N)
                    require(edge not in edges, "repeated dilation")
                    edges.add(edge)
        require(3*good >= B**2, "coprime grid lower bound")
    require(3*len(edges) >= (n+1)*4**n, "total lower bound")
    return len(edges)


def audit_shape(m, r, h):
    v, u, K, e, _, C = parameters(m, h)
    q, s = e+1, m
    f = raw(m, h, 1, 1)
    forms = [(v, -12*v*u**4, -v*K), (v, 12*v*u**4, -v*K),
             (u, -12*u**2*v**3, u*K), (u, 12*u**2*v**3, u*K)]
    for coeff, root in zip(forms, f):
        terms = [1]
        for degree in range(1, 7):
            prod = [0]*(len(terms)+2)
            for i, a in enumerate(terms):
                for j, b in enumerate(coeff):
                    prod[i+j] += a*b
            terms = prod
            require((terms[0]-1) % m == 0, "diagonal center")
            require(sum(a*q**(2*degree-k)*s**k for k, a in enumerate(terms)) == root**degree,
                    "phase expansion")
    for size in (1, 10, 100):
        M = 4*size+1
        N = C*M
        roots = {}
        for k in range(M):
            t = m*(N//(m*f[0])+k+1) + r
            edge = tuple(t*z for z in f)
            validate(edge, m, r, h, N)
            for z in edge:
                roots[z] = roots.get(z, 0)+1
        require(max(roots.values())*size < M, "transversal bound")


def self_test(change):
    edge = raw(7, 3, 2, 1)
    N = edge[0]-1
    z, x, y, w = edge
    validate((z, x, y, w+7*change), 7, 1, 3, N)
    print("CONTROL_OK")


def main():
    if "--self-test" in sys.argv:
        self_test(int("--control" not in sys.argv))
        return
    cases = []
    for m in (1, 2, 3, 7, 12, 97):
        for r in sorted({0, 1 % m, m-1}):
            for h in (1, 3, 100):
                audit_shape(m, r, h)
                C = parameters(m, h)[5]
                for n, extra in ((0, 0), (1, C//2), (3, 1), (5, C*4**5*3-1)):
                    cases.append([m, r, h, n, count(m, r, h, n, extra)])
    for a in (8, 16, 32, 63):
        B = 2**a
        m, h = 7, 100
        C = parameters(m, h)[5]
        for i, j in ((B, B), (2*B-1, 1)):
            f = raw(m, h, i, j)
            for N in (C*B**2, 4*C*B**2-1):
                t = m*(N//(m*f[0])+1) + 1
                validate(tuple(t*z for z in f), m, 1, h, N)
    constants = {"denominator": 3, "cases": len(cases)}
    print(json.dumps(cases, separators=(",", ":")))
    print("grid fraction 1/3 = %.9f, minimum sampled slack = %.9f" %
          (1/3, min(c/((n+1)*4**n)-1/3 for m, r, h, n, c in cases)))
    print("checks passed", constants)
    if "--constants" in sys.argv:
        source = Path(__file__)
        record = {"script": source.name, "script_sha256": sha256(source.read_bytes()).hexdigest(),
                  "constants": constants}
        source.with_name("constants.json").write_text(json.dumps(record, indent=2)+"\n")


if __name__ == "__main__":
    main()

"""Exact finite checks of Euler normalization and a divergent-height subfamily."""
from fractions import Fraction
from hashlib import sha256
from math import gcd, lcm
from pathlib import Path
import json
import sys


def require(ok, label):
    if not ok:
        print("VIOLATION: " + label)
        raise SystemExit(10)


def euler(U, V, H):
    L = U*U + 3*V*V
    z = H*((U+3*V)*L-H**3)
    x = L*L+(3*V-U)*H**3
    y = (U+3*V)*H**3-L*L
    w = H*(H**3-(U-3*V)*L)
    return z, x, y, w


def inverse(z, x, y, w):
    A = Fraction(z+w, x+y)
    D = Fraction(w-z, x+y)
    E = Fraction(y-x, x+y)
    v = (1-A**3)/(3*(D+A*E))
    u = A*A+3*v*E
    H = lcm(u.denominator, v.denominator)
    require(u*u+3*v*v == A and 0 < u < 1 and 0 < v < 1, "inverse range")
    return int(H*u), int(H*v), H


def content_test(U, V, H, G):
    L = U*U+3*V*V
    s, d, g = gcd(V, H**3-U**3), gcd(H, L), gcd(H*H, L)
    require(gcd(s, H) == gcd(g, V) == 1, "CRT coprimality")
    require(G % (s*d*g) == 0 and 6*s*d*g % G == 0, "content sandwich")
    require(G % (d*d) == 0, "square divisor")


def normalized(U, V, H):
    raw = euler(U, V, H)
    G = gcd(*raw)
    content_test(U, V, H, G)
    z, x, y, w = edge = tuple(a//G for a in raw)
    require(z**3+w**3 == x**3+y**3, "cubic identity")
    require(G*(x+y) == 6*V*H**3, "sum identity")
    if 0 < z < x <= y < w:
        require(inverse(*edge) == (U,V,H), "inverse failed")
        P, Q = w*w-w*z+z*z, x*x-x*y+y*y
        require(G*P**2*(P*(w-z)+Q*(y-x)) == 2*H**4*(P**3-Q**3),
                "difference identity")
        for p in (5, 7, 11, 13, 17, 19):
            if p % 3 == 2 and w % p and (w-y) % p == 0:
                require((G//gcd(G,H*H)) % p == 0, "top pair numerator condition")
            if z % p and all((a-z) % p == 0 for a in edge):
                require((G//gcd(G,H*H)) % p == 0, "missing numerator factor")
    return G, edge


def sharp_chart(M):
    distinct = set()
    for a in range(1, M+1):
        for b in range(1, M+1):
            if gcd(a, b) != 1:
                continue
            H = a*a + 3*b*b
            for c in range(1, M+1):
                for d in range(1, M+1):
                    U, V = a*c-3*b*d, a*d+b*c
                    if U <= 0 or V >= H or gcd(H,c*c+3*d*d) != 1:
                        continue
                    if gcd(V,H**3-U**3) != 1:
                        continue
                    raw = euler(U,V,H)
                    if gcd(*raw) != H*H:
                        continue
                    G, edge = normalized(U,V,H)
                    z, x, y, w = edge
                    if 0 < z < x <= y < w:
                        require(edge not in distinct, "duplicate quadratic norm parameters")
                        require((x+y) % 3 == 0 and w < 6*H*H, "critical height regime")
                        distinct.add(edge)
    require(len(distinct) > 0, "no critical examples")
    print("first critical edge", min(distinct, key=lambda e: (e[3],e)))
    return len(distinct)


def main():
    if "--self-test" in sys.argv:
        G = gcd(*euler(10, 7, 19))
        content_test(10, 7, 19, G if "--control" in sys.argv else G+1)
        print("CONTROL_OK")
        return
    total, ordered = 0, 0
    for H in range(1, 61):
        for U in range(1, H+1):
            for V in range(1, H+1):
                if gcd(U,V,H) != 1:
                    continue
                total += 1
                _, (z, x, y, w) = normalized(U,V,H)
                ordered += int(0 < z < x <= y < w)
    for edge in ((1,9,10,12), (8,687,1044,1135), (1,11161,11468,14258),
                 (6,551,3337,3342), (2055,4904,13096,13305)):
        _, check = normalized(*inverse(*edge))
        require(check == edge, "taxicab example")
    for H in (10**5,10**10,10**30):
        for U,V in ((1,1),(H-1, H-1),(H//2+1,H//3)):
            if gcd(U,V,H) == 1:
                normalized(U,V,H)
    for p in (5, 11, 17, 23, 29):
        for k in (4, 12, 100):
            for U in (1, 5, 200, 2000):
                source = [x for x in range(U, 6*U) if x % p != 0 and x % 3 == 1]
                buckets = {}
                for x in source:
                    buckets.setdefault((k*x//U,x % p), []).append(x)
                band = max(buckets.values(),key=len)
                require(len(band)*k*6*p >= len(source), "colored thinning")
                require((max(band)-min(band)) % p == 0 and k*max(band) <= (k+1)*min(band),
                        "residue coherence")
    cases = sharp_chart(19)
    constants = {"total": total, "ordered": ordered, "chart": cases}
    print(json.dumps(constants, sort_keys=True))
    print("ordered share = %d/%d = %.8f" % (ordered,total,ordered/total))
    if "--constants" in sys.argv:
        p = Path(__file__)
        record = {"script":p.name,"script_sha256":sha256(p.read_bytes()).hexdigest(),
                  "constants":constants}
        p.with_name("constants.json").write_text(json.dumps(record,indent=2)+"\n")


if __name__ == "__main__":
    main()

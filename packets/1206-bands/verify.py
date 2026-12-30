"""Finite calibrations for the band selection argument. No asymptotic inference."""
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations
from math import gcd
from pathlib import Path
import json
import sys


def require(ok, label):
    if not ok:
        print("VIOLATION: " + label)
        raise SystemExit(10)


def powers(delta, eta):
    a = Q(1,9)-delta
    d = Q(1,3)+Q(1,100)
    main = Q(8,9)+4*delta
    error = Q(8,9)-Q(1,100)
    decay = Q(7,9)+2*delta
    terms = {
        "largest pair": Q(15,11)**3-2,
        "whole band": 2-Q(11,10)*Q(3,2),
        "phase": 1-Q(8*(6+6+1+1),200),
        "prior degree trim": d-Q(1,3)-eta/(3*(1-eta)),
        "doubles": (1-a)-(1-2*a),
        "tiny": (1-a)-(Q(6,5)*(1-a)-2*a),
        "resonant": error-(1-Q(12,5)*a),
        "variance": 2*error-(main+1-Q(7,5)*a),
        "far": eta*decay-3*delta,
        "near": main-eta*decay-error,
        "overlap": (1-a)-(1+d-5*a*(1-eta)**4),
        "outgoing": decay-(Q(4,9)+2*delta),
        "incoming": Q(4,9)+2*delta-2*delta,
    }
    for r in (3,4):
        terms["cycle%d" % r] = (1-a)-(1+(r-1)*d-3*r*a*(1-eta)**4)
    for name,value in terms.items():
        require(value > 0, name)
    require(main == Q(4,3)-4*a == 1-a+3*delta, "oversampling power")
    require(decay == 1-2*a, "decay power")
    return min(terms.values())


def size(s):
    return bin(s).count("1")


def test_graph(fault):
    pairs = [(1<<i) | (1<<((i+1)%8)) for i in range(8)]
    heavy = []
    for s in range(256):
        if size(s) > 4:
            continue
        support = sum(1<<i for i,p in enumerate(pairs) if p & s == p)
        if max(size(support & mask) for mask in (85,170)) > 1:
            heavy.append(support)
    ok = [f for f in range(256) if all(f & s for s in heavy)]
    best = min(ok,key=size)
    require(size(best) == 4 and 45 in ok, "minimal marking size")
    if fault:
        best &= best-1
    require(all(best & s for s in heavy), "unmarked independent set exceeds capacity")
    return len(ok)


def slope_tests(limit):
    by_sum = {}
    count = 0
    for i in range(1,limit+1):
        for j in range(i,limit+1):
            by_sum.setdefault(i**3+j**3,[]).append((i,j))
    for group in by_sum.values():
        for (z,w),(x,y) in combinations(group,2):
            require(z < x < y < w, "strict order")
            r = x+y-z-w
            require(r > 0 and 3*(w-y)*(w-x)*(x+y) % r == 0, "gap divides")
            norm = w*w+w*y+y*y
            require(r*norm >= (x-z)*y*(y-z), "gap lower bound")
            slopes = [(w-y,x-z,w+y,x+z, x*x+x*z+z*z, norm),
                      (w-x,y-z,w+x,y+z, y*y+y*z+z*z, w*w+w*x+x*x),
                      (w+z,y+x,w-z,y-x, y*y-y*x+x*x, w*w-w*z+z*z)]
            product = 1
            for top,bot,M,N,c,d in slopes:
                g = gcd(top,bot)
                u,v = top//g,bot//g
                product *= v
                require(u*d == v*c and bot-top == r, "norm slope")
                require(3*u*M*M-3*v*N*N == (v**3-u**3)*g*g, "conic")
                require(gcd(g,M,N) <= 2*gcd(z,x,y,w), "conic content")
                for p in (2,5,11,17,23,29,41,47):
                    for value in (u,v):
                        while value % (p*p) == 0:
                            value //= p*p
                        require(value % p != 0, "inert slope valuation")
            require(product*r <= 3*(x-z)*(y-z)*(x+y), "denominator product")
            count += 1
    return count


def fractions():
    total = 0
    for q in range(-20,21):
        if not q:
            continue
        seen = set()
        for A in range(1,65):
            for B in range(1,A+1):
                t = abs(A**3+q*B**3)
                if t == 0 or gcd(A,B)>1:
                    continue
                require(gcd(B,t)==1, "denominator not a unit")
                key = (t,B.bit_length(),A*pow(B,-1,t) % t)
                require(key not in seen, "two fractions in one residue bin")
                seen.add(key)
                total += 1
    return total


def main():
    if "--self-test" in sys.argv:
        test_graph("--control" not in sys.argv)
        print("CONTROL_OK")
        return
    gap = powers(Q(1,10000),Q(1,100))
    for d in (1,2,3,4,5):
        for e in (8,9,10,11,12):
            powers(Q(d,10000),Q(e,1000))
    constants = {"edges": slope_tests(512), "fractions": fractions(),
                 "masks": test_graph(False), "margin": str(gap)}
    print(json.dumps(constants,sort_keys=True))
    print("minimum slack = %s = %.8f" % (gap,float(gap)))
    if "--constants" in sys.argv:
        p = Path(__file__)
        record = {"script":p.name,"script_sha256":sha256(p.read_bytes()).hexdigest(),
                  "constants":constants}
        p.with_name("constants.json").write_text(json.dumps(record,indent=2)+"\n")


if __name__ == "__main__":
    main()

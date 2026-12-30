"""Reconstruct the two Lean packing hypotheses from the compressed rows."""
from collections import defaultdict
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import gzip
import json
import math
import sys


DATA = Path(__file__).resolve().parents[1] / "smooth" / "data"
DIGESTS = {"delta": "817d2cb359c2ab28a6e825191c42654901dc7d5d5eee838e8db8b35c0ce35132",
           "dstar": "8f9343bab113673dbd2cc05f0c720e930e082736d5d1673d534a807ed4de8bf0"}
LIMIT = 350000
SCALE = 2**128
PRIMES = [n for n in range(2,312) if all(n % d for d in range(2,math.isqrt(n)+1))]
MODULUS = math.prod(PRIMES)
PHI = math.prod(p-1 for p in PRIMES)


def require(ok, label):
    if not ok:
        print("VIOLATION: " + label)
        raise SystemExit(10)


def rows(name):
    path = DATA / ("cert_" + name + ".tsv.gz")
    require(sha256(path.read_bytes()).hexdigest() == DIGESTS[name], "input digest")
    with gzip.open(path, "rt", encoding="ascii") as f:
        for line in f:
            if line.startswith("#"):
                continue
            tag,*words = line.split()
            yield tag,tuple(map(int,words))


def clique(vertices, pairs):
    require(pairs >= 2 and len(vertices) == 2*pairs, "pair count")
    require(vertices == tuple(sorted(set(vertices))), "overlap or unsorted endpoints")
    require(0 < vertices[0] and vertices[-1] <= LIMIT, "root range")
    values = {a**3+b**3 for a,b in zip(vertices[:pairs],reversed(vertices))}
    require(len(values) == 1, "unequal cube sums")
    return vertices


def check_smooth(support):
    power = MODULUS**19
    for s in support:
        require(power % s == 0, "root not a divisor of Q^19")


def harmonic():
    load = defaultdict(int)
    value = 0
    for tag,t in rows("delta"):
        require(tag in ("E","M"), "unknown logarithmic row")
        if tag == "M":
            m,y,*vs = t
            vs = clique(tuple(vs),m)
        else:
            m,y,vs = 2,t[-1],clique(t[:-1],2)
        require(y > 0, "nonpositive weight")
        value += (m-1)*y
        for s in vs:
            load[s] += y
    check_smooth(load)
    cap = max(s*v for s,v in load.items())
    require(cap == 1000477296 and value == 1633743800, "harmonic packing")
    return Fraction(value,cap)


def absorb(table,events,load,cap):
    require(cap > 0 and max(load.values()) <= cap, "unit packing overflow")
    value = 0
    for c in sorted(events):
        value += events[c]
        table[c] = max(table[c],-(-value//cap))


def jumps():
    source = {"BE":[],"BM":[]}
    table = defaultdict(int)
    support = set()
    cap = None
    for tag,t in rows("dstar"):
        if tag in ("UE","UM"):
            require(cap is None, "dictionary after blocks")
            vs = clique(t,2) if tag == "UE" else clique(t[1:],t[0])
            source["B"+tag[1]].append(vs)
            support.update(vs)
        elif tag == "BLK":
            if cap is not None:
                absorb(table,events,load,cap)
            cap = t[2]
            events,load = defaultdict(int),defaultdict(int)
        else:
            require(tag in source and cap is not None, "unexpected block row")
            i,y = t
            require(0 <= i < len(source[tag]) and y > 0, "invalid reference or weight")
            vs = source[tag][i]
            events[vs[-1]] += (len(vs)//2-1)*y
            for s in vs:
                load[s] += y
    check_smooth(support)
    absorb(table,events,load,cap)
    level = scaled = count = 0
    for c in sorted(table):
        if table[c] > level:
            delta = table[c]-level
            scaled += delta*SCALE//c
            level = table[c]
            count += 1
    require(scaled >= 438776216717047687528183135694264680416, "insufficient sum of jumps")
    return scaled,count,level


def main():
    if "--self-test" in sys.argv:
        absorb(defaultdict(int),{12:1},{1:1,9:1,10:1,12:1 if "--control" in sys.argv else 2},1)
        print("CONTROL_OK")
        return
    require(MODULUS == 195133959955058134502488637025552252876537200920889365778484014616008832503770745901542489344429915739687480227261852231729170, "prime product")
    require(PHI == 18894576250014090020863943581620556079667892082588256716100179611643638244498862386508118725317655684710400000000000000000000, "totient")
    for p in PRIMES:
        s = 1
        while s*p <= LIMIT:
            s *= p
        check_smooth([s])
    for d in (1,2,7,10**18):
        for v in (1,d,d+1,2*d-1,2*d,2*d+1):
            t = defaultdict(int)
            absorb(t,{12:v},{12:d},d)
            require((t[12]-1)*d < v <= t[12]*d, "ceiling")
    ratio = Fraction(PHI,MODULUS)
    log_bound = 1-ratio*harmonic()
    value,count,level = jumps()
    natural_bound = 1-ratio*Fraction(value,SCALE)
    require(log_bound <= Fraction(841882109,10**9), "logarithmic conclusion")
    require(natural_bound <= Fraction(875144426857,10**12), "ordinary conclusion")
    constants = {"scaled":str(value),"jumps":count,"level":level}
    print(json.dumps(constants,sort_keys=True))
    for label,bound in (("logarithmic",log_bound),("ordinary",natural_bound)):
        ceiling = -(-bound.numerator*10**12//bound.denominator)
        print("%s upper bound <= %d/10^12 = 0.%012d" % (label,ceiling,ceiling))
    if "--constants" in sys.argv:
        p = Path(__file__)
        record = {"script":p.name,"script_sha256":sha256(p.read_bytes()).hexdigest(),
                  "constants":constants}
        p.with_name("constants.json").write_text(json.dumps(record,indent=2)+"\n")


if __name__ == "__main__":
    main()

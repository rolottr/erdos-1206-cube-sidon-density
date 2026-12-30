"""Small exact checks for logarithmic thinning. No optimisation or asymptotic inference."""
from hashlib import sha256
from pathlib import Path
import json
import sys


def require(ok, label):
    if not ok:
        print("VIOLATION: " + label)
        raise SystemExit(10)


def separated(k, p, q):
    return k*q <= (k+1)*p or (k+1)*p < q


def geometry(K, edge):
    z, x, y, w = edge
    require(0 < z < x <= y < w and x**3+y**3 == z**3+w**3, "invalid collision")
    if not all(separated(4*K, p, w) for p in (z, x)):
        return False
    pairs = ((x-z, w-y), (y-z, w-x), (x+y, z+w))
    for a, b in pairs:
        require(a > b and (K*a < (K+1)*b or K*b < a), "compact ratio survived")
    near = 4*K*w <= (4*K+1)*z
    if near:
        require(K*(x-z) < (K+1)*(w-y), "near endpoint")
    else:
        require((4*K+1)*x < w and K*(w-y) < x-z, "far endpoint")
    return True


def validate_band(k, U, T, source, band):
    require(set(band).issubset(source) and band, "empty or outside source")
    require(U <= min(band) and max(band) < T*U, "band outside shell")
    require(k*max(band) <= (k+1)*min(band), "band too wide")
    require(U <= k*T*len(band), "lower count failed")


def densest(k, U, T, source):
    buckets = {}
    for p in source:
        if U <= p < T*U:
            buckets.setdefault(k*p//U, []).append(p)
    band = max(buckets.values(), key=len)
    validate_band(k, U, T, source, band)
    return band


def check_tail(c, N, heights):
    source = set(range(0, N, c))
    deleted = {n for w in heights for n in range(w, N, w) if n in source}
    require(len(deleted) <= sum(N//w for w in heights), "divisor union")
    require(2*c*len(source-deleted) >= N, "loss of lower density")


def main():
    if "--self-test" in sys.argv:
        source = list(range(8, 24))
        band = densest(4, 8, 3, source)
        if "--control" not in sys.argv:
            band = band + [23]
        validate_band(4, 8, 3, source, band)
        print("CONTROL_OK")
        return
    sums = {}
    hits = 0
    survivors = 0
    for b in range(1, 501):
        for a in range(1, b+1):
            t = a**3 + b**3
            for x, y in sums.get(t, []):
                hits += 1
                for K in range(1, 41):
                    survivors += geometry(K, (a, x, y, b))
            sums.setdefault(t, []).append((a, b))
    require(hits > 0 and survivors > 0, "inactive geometric probes")
    for K in (2, 3, 5, 10, 40, 1000, 10**12):
        for v, u in ((8*K+1, 8*K+2), (1, 8*K+10)):
            q = 1000*u**10
            a = 12*u**2*(u**6-v**6)
            edge = (v*(q*q-a-12*u**4*q), v*(q*q-a+12*u**4*q),
                    u*(q*q+a-12*u*v**3*q), u*(q*q+a+12*u*v**3*q))
            require(geometry(K, edge), "endpoint geometry not tested")
    probes = 0
    for K in (1, 2, 5, 23):
        k = 4*K
        for c in (1, 2, 3, 10):
            T = 2*c
            U = 1
            prev = 0
            for _ in range(2):
                source = list(range(U, T*U, c))
                best = densest(k, U, T, source)
                require((k+1)*prev < min(best), "cross-band separation")
                prev = max(best)
                U *= T*(k+2)
                probes += 1
            for i in (0, 1, 3, 10, 100):
                V = (T*(k+2))**i
                for N in (T*V, T*V+1, T*V*T*(k+2)-1):
                    require(N < T*T*(k+2)*V, "scale transfer")
    for c in (1, 2, 5, 10):
        for N in (1, 2, 7, 100, 999, 10000, 100001):
            check_tail(c, N, [(i+2*c+1)**2 for i in range(500)])
    for w in range(2, 60):
        for z in range(1, w):
            for t in (1, 2, 100, 10**20):
                require(not separated(w, t*z, t*w), "prefix dilation survives")
    print("relative window 1/4 = %.6f" % (1/4))
    constants = {"edges": hits, "probes": probes, "survivors": survivors}
    print(json.dumps(constants, sort_keys=True))
    if "--constants" in sys.argv:
        p = Path(__file__)
        record = {"script": p.name, "script_sha256": sha256(p.read_bytes()).hexdigest(),
                  "constants": constants}
        p.with_name("constants.json").write_text(json.dumps(record, indent=2)+"\n")


if __name__ == "__main__":
    main()

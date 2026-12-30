# Many collisions locally in a fixed progression

Fix positive integers m,h and 0 ≤ r < m. There is a positive integer C such that whenever N ≥ C·4ⁿ, there are at least
(n+1)4ⁿ/<!-- const:denominator -->3<!-- /const --> distinct quadruples
N < z < x < y < w ≤ (1+1/h)N all congruent to r modulo m with z³+w³=x³+y³.
Taking the largest such n gives Ω_{m,h}(N log N). The unrestricted asymptotic questions about independent sets do not follow from an edge count.

Use the square gap ratio (u/v)², adapting [Agustin, §2 and Appendices B,D](https://zenodo.org/records/25166279). Put v=2hm+1, u=v+m, K=12u²(u⁶−v⁶), S=vK+12vu⁴+uK+12u²v³, e=6m(2h+1)(S+1), D=(u+1)(2e+1)², C=4hmD.

At scale B=2ᵃ, 0≤a≤n, take B≤i<2B and 1≤j≤B. Require gcd(Q,j)=1 where Q=e i+1. If this fails, a common divisor d is between 4 and B since e is a multiple of 6. At most B/d choices of j and 2B/d choices of i work for each d. Indeed d must be coprime to e and the possible i occupy a single class. The union bound costs at most 2B²/3 by summing 1/(d(d−1)).

Set R=mj. Before scaling take

- z,x = v(Q²−KR² ∓ 12u⁴QR),
- y,w = u(Q²+KR² ∓ 12uv³QR).

The identities follow by expansion. Since Q>(2h+1)SR and R≤Q, the sum of the four error terms vKR², 12vu⁴QR, uKR², 12u²v³QR is less than Q²/(2h+1). This gives strict ordering, 2h(w−z)≤z and w≤DB². All four entries are 1 modulo m.

Multiply by t=m(⌊N/(mz)⌋+k+1)+r, 0≤k<4ⁿ⁻ᵃ. Then tz>N and tw≤N(1+1/(2h))+2m·4ⁿ⁻ᵃ DB²≤N(1+1/h).
From the output recover j/Q by taking the ratio of x−z=24vu⁴QR and u(x+z)+v(y+w)=4uvQ². Coprimality recovers j,Q and hence i, the dyadic scale and t. Each scale supplies at least 4ⁿ/3 distinct edges.

The verifier exhausts the construction on <!-- const:cases -->180<!-- /const --> boxes specified in verify.py and probes endpoints through scale 2⁶³. This is finite calibration. The proof makes no inference from the observed counts.

## Deletion bound and phase probes

Set i=j=1. For a finite deletion set D take M=4|D|+1 and N≥CM. The same choice of t works for k from 0 to M−1. For each of the four positive coordinates, the scaled value is strictly increasing with k. Thus at most 4|D| indices can be lost, leaving a collision disjoint from D.

For every sampled progression and relative width, the check also counts incidences at deletion sizes 1, 10 and 100. It compares binary form powers through degree six with scalar evaluation and checks the pure Q leading coefficients modulo m. These are calibration tests for the polynomial-phase discussion in the separate research note. No equidistribution assertion is verified by sampling.

# Erdős Problem #1206: Improved Asymptotic Density Upper Bound for Cube-Sidon Sets ($\limsup |A|/N \le \text{<!-- const:ub_ceil6 -->0.886145<!-- /const -->}$)

**Outcome: PARTIAL.** Let $A \subseteq \{1, \dots, N\}$ be a *cube-Sidon* set, meaning all pairwise sums $a^3 + b^3$ ($a \le b$ in $A$) are distinct. Erdős Problem #1206 asks whether $|A| \gg N$ is possible. We prove, via a self-certifying exact integer-weight packing certificate verified with zero external solver trust in Python 3 standard library:

1. **Asymptotic upper bound:**
   $$\limsup_{N \to \infty} \frac{|A \cap \{1, \dots, N\}|}{N} \le \text{<!-- const:ub_ceil9 -->0.886144971<!-- /const -->} \quad (\le \text{<!-- const:ub_ceil6 -->0.886145<!-- /const -->}),$$
   strictly improving the December 2026 record $\limsup |A|/N \le 0.898372613$ ($\le 0.898373$; Bitmatico, Zenodo 25582645).
2. **Explicit all-$N$ bound:**
   $$|A \cap \{1, \dots, N\}| < \text{<!-- const:ub_ceil9 -->0.886144971<!-- /const -->}\,N + \text{<!-- const:ie_additive_const -->1137897897984<!-- /const -->} \qquad \text{for every } N \ge 1.$$

The main question of Erdős Problem #1206 (whether $\limsup |A|/N > 0$ or $= 0$) remains open.

## Proof Method (Exact Rational Dual Certificate)

Let $P$ be the first **<!-- const:num_primes -->28<!-- /const -->** primes (up to $p_{\max} = \text{<!-- const:p_max -->107<!-- /const -->}$), with rough density $\rho = \prod_{p \in P}(1 - 1/p)$. Every positive integer factors uniquely as $n = g q$ with $g$ $P$-smooth and $q$ $P$-rough ($\gcd(q, \prod P) = 1$). Since cube collisions $a^3 + d^3 = b^3 + c^3$ ($1 \le a < b < c < d$) are scale-invariant, for each $P$-rough $q \le N$ the missing smooth elements $\{g \le N/q : gq \notin A\}$ must hit every $P$-smooth collision in $[1, N/q]$; hence there are at least $\tau_P(\lfloor N/q \rfloor)$ of them.

For each certificate level $1 \le i \le \text{<!-- const:num_levels -->64<!-- /const -->}$ with cutoff $h_i \le \text{<!-- const:h_max -->250000<!-- /const -->}$, we exhibit explicit positive integer weights $w_e > 0$ on $P$-smooth cube collisions $e = \{a, b, c, d\} \subseteq [1, h_i]$ such that:
- every smooth integer $x$ has incident weight $\sum_{e \ni x} w_e \le D_i$, and
- total weight $W_i = \sum_e w_e > (a_i - 1) D_i$.

Any hitting set $H$ of size $|H|$ satisfies $W_i \le \sum_e w_e |e \cap H| = \sum_{x \in H} \sum_{e \ni x} w_e \le D_i |H|$, proving $\tau_P(h_i) \ge a_i$ with zero solver trust. Setting $\delta_i = a_i - a_{i-1}$ ($a_0 = 0$) and summing over $P$-rough $q \le N$ gives:
$$N - |A| \ge \sum_{i} \delta_i R_P(N / h_i),$$
where $R_P(x)$ counts $P$-rough integers in $[1, x]$. By inclusion–exclusion over the $2^{|P|}$ squarefree divisors of $\prod_{p \in P} p$, $R_P(x) > \rho x - 2^{|P|-1}$, yielding
$$|A| < \left(1 - \rho \sum_{i} \frac{\delta_i}{h_i}\right) N + a_{\max} \cdot 2^{|P|-1},$$
with $a_{\max} = \text{<!-- const:a_max -->8478<!-- /const -->}$ and exact rational leading coefficient bounded above by **<!-- const:ub_ceil9 -->0.886144971<!-- /const -->**.

## Certificate Summary

| Quantity | Value |
|---|---|
| Prime set $P$ | First <!-- const:num_primes -->28<!-- /const --> primes ($p \le \text{<!-- const:p_max -->107<!-- /const -->}$) |
| Cutoff $h_{\max}$ | <!-- const:h_max -->250000<!-- /const --> |
| Distinct $P$-smooth collisions used | <!-- const:num_collisions -->115261<!-- /const --> |
| Certified levels $(h_i, a_i)$ | <!-- const:num_levels -->64<!-- /const --> (with $\tau_P(h_{\max}) \ge \text{<!-- const:a_max -->8478<!-- /const -->}$) |
| Total nonzero weighted entries | <!-- const:total_weighted_entries -->351183<!-- /const --> |
| Certified $\limsup |A|/N$ upper bound | **<!-- const:ub_ceil9 -->0.886144971<!-- /const -->** ($\le \text{<!-- const:ub_ceil6 -->0.886145<!-- /const -->}$) |
| Explicit additive constant $a_{\max} 2^{|P|-1}$ | <!-- const:ie_additive_const -->1137897897984<!-- /const --> |
| `cert_1206.json.gz` SHA-256 | `<!-- const:cert_sha256 -->3054000185ee292861b07aa2bc2b385239347bc86f0bcf9eb143153eb4da1cfb<!-- /const -->` |

## Context and Credit

Prior work consulted on 25 December 2026:
- Epoch Research (`epoch-research/LeanOpenProblems`, Dec 2026): Lean formalization of $|A| \le 0.938488 N + 254$;
- Txena (EPAD `smsbjp`, Dec 2026): Lean 4 proof of $|A| \le 0.924575667 N + 2^{20}$ using 12 primes and 256 disjoint collisions;
- Bitmatico (EPAD `tzjs2f`, [Zenodo 25582645](https://zenodo.org/records/25582645), 23 Dec 2026): 24 primes, $h \le 10\,000$, 130 levels giving $\limsup |A|/N \le 0.898372613$ ($\le 0.898373$), $|A| \le 0.898791 N + 122\,705$, and $|A| \le 0.9 N$ for all $N \ge 34$;
- `backlands420` ([`backlands420/erdos-1206-exact-to-439`](https://github.com/backlands420/erdos-1206-exact-to-439), 25 Dec 2026) and `thpvz1437` / OEIS A401479: exact finite values of $a(N)$ up to $N = 439$.

Our contribution extends the smooth-rough fractional-packing method to $h_{\max} = \text{<!-- const:h_max -->250000<!-- /const -->}$ with compact sparse integer-weight dual certificates, improving the asymptotic upper bound from $0.898373$ to **<!-- const:ub_ceil6 -->0.886145<!-- /const -->**.

## Verification (< 8 seconds, Python 3.8+ stdlib only)

```sh
python3 verify.py                       # Exact integer + Fraction verification of cert_1206.json.gz
python3 verify.py --self-test           # Planted bad identity, inflated a_i, load violation + control
python3 verify.py --self-test-violation # Exits 10 with VIOLATION: on planted fault
python3 independent/crosscheck.py       # Independent Counter + dual telescoping Fraction crosscheck
```

# Sidon sets of cubes · Erdős #1206

**v0.2.0 · Partial results**
Nicolas Fernando Martini · [nmartini.dev@gmail.com](mailto:nmartini.dev@gmail.com)

A root set $A$ is cube-Sidon if equal sums $a^3+b^3=c^3+d^3$ with $a,b,c,d\in A$ force the two pairs to agree up to order. Repeated entries are allowed. Write $g_3(N)$ for the maximum size of such a subset of $\{1,\ldots,N\}$.

**Neither part of [Erdős #1206](https://www.erdosproblems.com/1206) is settled.** Part (i) asks whether some fixed $c>0$ gives $g_3(N)\ge cN$ for every sufficiently large $N$. The set can change with $N$. Part (ii) asks for one infinite cube-Sidon set of roots of positive lower natural density, following the [formal statement](https://github.com/google-deepmind/formal-conjectures/blob/4679f3b8fc7b14b9fd3bc0a775e8847774225aca/FormalConjectures/ErdosProblems/1206.lean). Restricting such a set to positive roots up to $N$ would answer (i) affirmatively. The upper bounds below allow positive density.

| Quantity | Upper bound | Lean implication in [Orbit.lean](lean/LocalCubes/Orbit.lean) |
| --- | ---: | --- |
| $\limsup_{N\to\infty} g_3(N)/N$ | **0.875144426857** | `envelope_certificate` |
| Lower natural density of any one cube-Sidon set | **0.841882109** | `harmonic_certificate` |
| Upper logarithmic density of the same set | **0.841882109** | `harmonic_certificate` |

The first bound also applies to the upper natural density of any fixed set. The smaller bound uses the limsup of the sum of $1/n$ over positive roots up to $N$, divided by $\log N$. Summation by parts transfers it to lower natural density.

## How the certificates work

Factor a positive root as $rs$, where $s$ has only prime factors at most 311 and $r$ has none of those factors. For each fixed $r$, a row of $m$ disjoint pairs with equal cube sums forces at least $m-1$ omissions among the scaled roots. Nonnegative weights on the rows turn these requirements into a lower bound on omissions without counting a vertex beyond its capacity.

The [assigned intervals](packets/smooth/proof.md) give a ceiling of 0.875172475. The [improved calculation](packets/1206-orbit/proof.md) takes the strongest integer bound available at each cutoff across all 23 packings. The resulting 22,617 jumps end at 23,072 omissions. A separate packing with reciprocal vertex weights gives the logarithmic estimate.

### Scope of verification

* **Lean 4.34.1** proves the orbit inequalities, disjointness, harmonic estimates, Abel summation and numerical implications from the finite packing hypotheses. It also proves [local collision and deletion bounds](lean/LocalCubes.lean). For fixed positive $m,h$, every residue modulo $m$ contains $\gg_{m,h} N\log N$ distinct ordered collisions in $(N,(1+1/h)N]$ for all large $N$. Making that progression segment cube-Sidon requires linearly many deletions. The [thinning and Euler results](lean/README.md) restrict the collisions in a positive-lower-density subset. That subset depends on the chosen parameters.
* **Python** checks the [two compressed tables](packets/smooth/data), including cube identities, smoothness, weights, capacities, rounding and rational comparisons. The tables and the correspondence between the scripts and Lean hypotheses are outside the kernel. The other four packets test finite examples and boundary cases.
* **Prose** covers the [projective and polynomial phase arguments](lean/Extensions.md), additional [Euler content estimates](packets/1206-euler/proof.md), and a [band selection argument](packets/1206-bands/proof.md) for a single set with order $x^{8/9}/(\log x)^{2/3}$ roots in every large doubling interval. The latter uses [external counting and independence results](packets/1206-bands/counting.md) and still gives density zero. These arguments require separate review.

## Reproduction

Use Python 3.10 or later with the standard library, Bash, GNU coreutils and [Elan](https://github.com/leanprover/elan). Run from the repository root.

```sh
sha256sum --strict -c SHA256SUMS
python3 verify_gate0.py
(cd lean && lake exe cache get)
./verify_lean.sh
```

Gate 0 recomputes the constants in a temporary directory, checks marked values in the proof notes, and exercises planted failures and controls. For just the two headline estimates, run `python3 packets/1206-orbit/verify.py`. The Lean script builds and replays all eight local modules and compares [33 axiom reports](lean/axioms.txt) against the audited dependencies. It does not import the numerical tables or the upstream conjectures.

### Original v0.1.0 certificate

The [original proof and instructions](https://github.com/rolottr/erdos-1206-cube-sidon-density/blob/119056aab23964645d781eb770cb272b9646d574/README.md) use 28 primes and 64 levels. The original certificate, constants and both checkers are unchanged. They still give $g_3(N)<0.886144971N+1137897897984$ for every positive $N$.

```sh
python3 verify.py
python3 verify.py --self-test
status=0
python3 verify.py --self-test-violation || status=$?
test "$status" -eq 10
python3 independent/crosscheck.py
```

## Prior work

* [Txena](https://erdosproblemaday.com/submission/smsbjp) and [Bitmatico](https://zenodo.org/records/25582645) used finite packings. Bitmatico reported an asymptotic ceiling of 0.898373. The [earlier certificate in this repository](https://erdosproblemaday.com/submission/8fcjqv) gives 0.886144971.
* The local construction adapts [Jonathan Agustin’s parametrization and counting strategy](https://zenodo.org/records/25166279), especially §2 and Appendices B and D. [Garaev, Garayev and Konyagin](https://arxiv.org/abs/2602.08807) study collisions and Sidon sets in short intervals.
* [Davis and Codex](https://itsdavis.com/solved-conjectures/results/erdos-1206-sidon-cubes/) and [Bennet Luis Koch](https://zenodo.org/records/25694385) study infinite constructions at exponent $8/9$. Koch reports order $x^{8/9}/\log x$ in each large doubling interval.
* [OEIS A401479](https://oeis.org/A401479) and [Camilo Mariño’s computation through 560](https://github.com/camilomarino/erdos-1206-exact-560) concern finite maxima. We have not independently verified these external computations.

On 30 December 2026, [Erdős Ledger](https://erdosledger.com/api/problems/1206), [Erdős Problems AI](https://erdosproblems.ai/problems/1206), [Erdős Problem a Day](https://erdosproblemaday.com/problem/1206) and [MathMining](https://mathmining.xyz/) listed the problem as open. The [statement audits](https://github.com/BoltonBailey/formal-conjectures-ai-review/tree/main/audits/FormalConjectures/ErdosProblems/1206) discuss the formulation. No priority claim is made.

The [license](LICENSE) covers the v0.2.0 additions.

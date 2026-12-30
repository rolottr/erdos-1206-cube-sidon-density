# Partial results on Sidon sets of cubes

This directory contains partial results for [Erdős #1206](https://www.erdosproblems.com/1206). Neither positive-proportion question is decided. The Lean project is standalone and uses Mathlib v4.34.1. The [upstream statement](https://github.com/google-deepmind/formal-conjectures/blob/4679f3b8fc7b14b9fd3bc0a775e8847774225aca/FormalConjectures/ErdosProblems/1206.lean) uses a different toolchain. We compare the statements by reading their definitions. The project includes no formal bridge to the upstream file.

The construction uses [Agustin's quadratic parametrization and counting strategy, §2 and Appendices B,D](https://zenodo.org/records/25166279). The three gap fractions are from [Davis and Codex](https://itsdavis.com/solved-conjectures/results/erdos-1206-sidon-cubes/two-small-roots/), also used by [Koch](https://zenodo.org/records/25694385). For the existing general density bounds see [the project bibliography](../README.md#prior-work).

## Bounds and their evidence

Taking the best prefix of each of the 23 integer packings gives $\limsup g_3(N)/N\le0.875144426857$. A separate packing gives upper logarithmic density and lower natural density at most $0.841882109$ for any infinite example. [The certificate note](../packets/1206-orbit/proof.md) identifies the external rows, their verification, and the precise Lean hypotheses. The kernel checks the transfer from valid row packings to these numerical conclusions. The compressed input witnesses are checked in Python and have no proof term in this project.

The [band selection argument](../packets/1206-bands/proof.md) in prose gives a single set with $\asymp x^{8/9}/(\log x)^{2/3}$ roots in every sufficiently large doubling interval. It uses published analytic and combinatorial estimates. The logarithmic change leaves the exponent at $8/9$. It is outside the kernel proof.

## What the kernel checks

Write a collision as $z^3+w^3=x^3+y^3$, with $0<z<x\le y<w$. A set containing all four roots fails the Sidon property for its cubed image.

* [Local counting](LocalCubes.lean). Given positive integers $m,h$, one $C>0$ works for every residue $0\le r<m$. For all $N\ge C$, there are at least
  $$
  \frac{N}{12C}\left(1+\left\lfloor\log_4\lfloor N/C\rfloor\right\rfloor\right)
  $$
  distinct strictly ordered collisions within $(N,(1+1/h)N]$, entirely in residue $r$ modulo $m$. See `local_collisions`, [the grid](LocalCubes/Grid.lean), [the identities](LocalCubes/Form.lean), and [proof outline](../packets/1206-local/proof.md).
* [Local deletion cost](LocalCubes.lean). With the same explicit choice of C, deleting a finite set D can make that progression segment cube-Sidon only if $N<C(4|D|+1)$. See `deletion_bound` and `necessary_deletions`. The latter uses the ordered-pair definition from the upstream text.
* [Thinning](LocalCubes/Thin.lean). For every positive integer K and every A with positive lower density, there is a subset B of A still of positive lower density in which every collision satisfies
  $$
    R_1<1+1/K\ \text{or}\ R_1>K,\qquad R_2,R_3<1+1/K,
  $$
  where
  $$
  R_1=\frac{x-z}{w-y},\qquad R_2=\frac{y-z}{w-x},\qquad R_3=\frac{x+y}{z+w}.
  $$
  See `avoid_compact_ratios` and [proof outline](../packets/1206-thinning/proof.md). The lower density is the liminf of the fraction of naturals strictly below the cutoff. The theorem `lower_pos` converts this to an eventual linear inequality.
* [Exceptional dilations](LocalCubes/Tail.lean). Given also any sequence $0<z_i<w_i$ with $\sum_i1/w_i<\infty$, the same B may be required to contain no pair $t z_i,t w_i$ for any positive integer t. See `thin_with_exceptions`.

* [Euler arithmetic](LocalCubes/Euler.lean). The kernel verifies the polynomial identity and the rational inverse calculation. For the notation in the [Euler note](../packets/1206-euler/proof.md), if a dilation has a common nonzero residue modulo a prime p at least five, then p divides the reduced numerator of G/H². When p is 2 modulo 3, it suffices to check only the two largest roots. See `euler_identity`, `euler_inverse`, `euler_numerator`, and `top_pair`.
* [Forcing a numerator divisor](LocalCubes/Force.lean). For every positive-lower-density A and every sufficiently large such prime p, a positive-lower-density subset B of A forces p to divide this numerator for every remaining Euler collision. This follows by allowing different residues in different bands. See `thin_residue` and `force_numerator`. B depends on p.

* [Orbit bounds](LocalCubes/Orbit.lean). A row of m disjoint equal-sum pairs forces at least $m-1$ omissions. Nonnegative dual weights give a packing bound on one orbit. Disjoint orbit sums and complete coprime blocks give the logarithmic and ordinary bounds, with the latter uniform over independently chosen sets at each N. A summation by parts argument handles the lower density convention including zero. The statements `Orbit.harmonic_certificate`, `Orbit.finite_certificate` and `Orbit.envelope_certificate` specialize to the two packings and the improved prefix calculation, conditional on their finite certificates.

The quantifier over K comes **before** the choice of B. The proof gives no density bound independent of K. In particular it cannot discard every rational ratio by a diagonal limit.

## Reproduction

From the repository root, run `(cd lean && lake exe cache get)` to download the pinned Mathlib cache, then `./verify_lean.sh`. This builds the eight modules, replays them with `leanchecker`, and compares the axiom dependencies of the [33 targets](targets.txt) with the [expected dependencies](axioms.txt). Toolchain and Mathlib imports are trusted. To reproduce the finite witnesses and calibration tests, run `python3 verify_gate0.py` separately.

## Further arguments in prose

The [geometry and phase note](Extensions.md) discusses projective curves and polynomial phases. The [Euler note](../packets/1206-euler/proof.md) also gives the content bounds, summability argument and sharpness examples. These extensions and the band construction require separate mathematical review.

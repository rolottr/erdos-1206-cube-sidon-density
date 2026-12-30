# S-smooth packing and the best prefix of each packing

Let $g_3(N)$ be the largest size of a subset of $[1,N]$ whose cubes form a Sidon set. For any one infinite such set A the following bounds follow from the finite checks and the [Lean transfer theorems](../../lean/LocalCubes/Orbit.lean).
$$
 \underline d(A)\le 0.841882109,\qquad
 \overline\delta(A)\le 0.841882109,\qquad
 \limsup_N g_3(N)/N\le 0.875144426857 .
$$
Here $\overline\delta$ is upper logarithmic density, with denominator $\log N$. The last inequality also bounds upper natural density. These are upper bounds only. Neither positivity question is resolved.

## Source and trust boundary

The two gzip files in [the adjacent data directory](../smooth/data) supply both calculations. The [first verifier](../smooth/verify.py) uses 23 assigned intervals and gives the valid ceiling $0.875172475$. Our verifier reads the same rows and uses the best integer bound at each prefix across all packings. It needs no optimization software and ignores the assigned block endpoints. The log packing is unchanged.

Lean checks the implications from the finite packing hypotheses, including the prime product, totient and the final rational comparisons. The [Python verifier](verify.py) checks the finite witnesses, with both gzip SHA-256 values pinned. The compressed data and the Python-to-Lean correspondence below are outside the kernel. This is a hybrid calculation with no claim of an end-to-end Lean theorem for these decimals.

## Correspondence with the Lean statements

1. For the 64 primes through 311 put $Q=\prod p$ and $M=350000$. The script generates the primes by trial division. The explicit list in `factors` has the same product and totient, checked in Lean and compared in the script. Take S to be the finite union of vertices in the respective dictionary. Every s is positive, at most M, and divides $Q^{19}$. This supplies `Smooth`. For any two labels $rs=r's'$ with r and $r'$ coprime to Q, each smooth factor divides the other. Thus `disjoint_sum` charges any omitted root at most once.
2. Each row has $2m$ strictly increasing distinct roots. Pair them from opposite ends. The script checks equality of the m sums of two cubes. The pair indices, smaller endpoints and larger endpoints give the data of `Row`. In a Sidon set at most one pair can survive multiplication by r intact, so the omitted indicator z has row sum at least $m-1$. Lean checks this in `clique`. Nonnegative row weights, incidence loads bounded by $D w(s)$, and a weighted sum of demands at least $D L$ give `Packed` and hence $\sum_s w(s) z(rs)\ge L$.
3. For the log table we take $w(s)=1/s$. Direct summation gives $D=1000477296$ for the maximum of s times its load, and weighted demand $1633743800$. The theorem `harmonic_certificate` sums over complete blocks of Q coprime residue positions up to $N/M$, using $\sum 1/r\ge (\phi(Q)/Q)H_{\lfloor N/(QM)\rfloor}$. The logarithmic estimate follows from the harmonic bounds, and the natural lower estimate uses summation by parts with a unit correction for zero.
4. For each of the 23 ordinary packings we verify the unit load bound separately on its **whole** set of rows. For any positive integer c, restrict to rows whose largest vertex is at most c. Nonnegative loads only decrease. With V the union of their vertices, $w(s)=1$ and L the restricted weighted demand divided by the original denominator, we obtain a witness for `Packed V`. The omitted count is integral, so rounding L upward is valid.
5. The restricted demand changes only at row maxima. At each event store the largest rounded bound contributed there, then take the running maximum over increasing events. At any positive jump c some packing at that c realizes the new level, and the sum of all jumps through c equals this level. This gives `JumpTable`. For an orbit r the largest c with $rc\le N$ supplies all its charges. `jump_table_row` and `jump_sum` prove
$$
 N-|A_N\cap[1,N]|
 \ \ge\ \frac{\phi(Q)}{Q}\left(\sum_c\frac{\Delta_c}{c}\right)N
            -\phi(Q)\sum_c\Delta_c .
$$
The sets $A_N$ can be chosen independently, in particular as finite maximizers. There are <!-- const:jumps -->22617<!-- /const --> positive jumps ending at <!-- const:level -->23072<!-- /const --> omissions. The sum of the floors of $2^{128}\Delta_c/c$ is <!-- const:scaled -->438776216717047687528183135694264680416<!-- /const -->. This is a lower bound on the scaled sum. The numerical conclusion uses `envelope_certificate`. The original interval calculation also has its own implication `finite_certificate`.

## Checks

Reproduce at the repository root with `python3 packets/1206-orbit/verify.py`. The script rejects a single overloaded vertex in a four-root packing under `--self-test` and accepts the exact-capacity control with `--self-test --control`. The ordinary run tests ceilings at denominator boundaries and the largest allowed powers of each prime. Run `python3 verify_gate0.py` to reproduce all constants and check the controls. For the Lean run see [the project README](../../lean/README.md).

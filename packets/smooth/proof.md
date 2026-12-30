# Assigned intervals and harmonic weights

The two compressed files contain only integer data. Run `python3 packets/smooth/verify.py` from the repository root. The [prefix calculation](../1206-orbit/proof.md) reuses both tables and improves the finite bound. All density comparisons here are upper bounds. The checks of individual examples at the end of the program give no asymptotic estimates.

For each positive integer write $n=rs$, with $s$ supported on the first <!-- const:N_PRIMES -->64<!-- /const --> primes (through <!-- const:MAX_P -->311<!-- /const -->) and $r$ coprime to their product $Q$. Every vertex in the tables is at most <!-- const:M_LIMIT -->350000<!-- /const -->. A row lists distinct vertices in increasing order. Pair the extremes, then the next extremes, and so on. The sums of cubes agree across all pairs. Among $m$ such disjoint pairs, at least $m-1$ vertices must be omitted, even after scaling the whole row by the same $r$.

## Logarithmic density

In `cert_delta.tsv.gz`, an E record has four vertices followed by a weight. An M record gives the number of pairs, the weight, then the vertices. Write $L(s)$ for the incident weight at $s$. The script checks $sL(s)\le D$ with $D=$ <!-- const:DELTA_D_EFF -->1000477296<!-- /const -->. The sum of row weights times their omission requirements is $R=$ <!-- const:DELTA_RHS -->1633743800<!-- /const -->. Thus the sum of $1/s$ over omitted vertices on a full orbit is at least $R/D$. Summing with weights $1/r$ and using complete coprime blocks gives the ceiling $1-(\varphi(Q)/Q)R/D\le$ <!-- const:DELTA_CEILING -->0.841882109<!-- /const -->. See `harmonic_certificate` for the limiting argument and the lower natural density consequence.

## Finite sets

In `cert_dstar.tsv.gz`, UE and UM give zero-based dictionaries of four-vertex and multi-pair rows. A BLK header supplies an interval $[A,B)$ and a positive capacity, where $B=0$ denotes infinity. BE and BM give a dictionary index and positive weight. Each of the <!-- const:DSTAR_BLOCKS -->23<!-- /const --> blocks has vertex loads at most its capacity. At a cutoff in its interval, restrict the block to rows with largest vertex at most the cutoff. The ceiling of their weighted demand divided by the capacity is a valid integer omission bound. Keep the running maximum, including across block boundaries, since a bound valid at a smaller cutoff remains valid.

The resulting step function has <!-- const:DSTAR_TOTAL_JUMPS -->18707<!-- /const --> positive jumps. For jumps $d_c$ at cutoffs $c$, the sum of $\lfloor 2^{128}d_c/c\rfloor$ equals <!-- const:DSTAR_SCALED -->438677648271731583673423625186294918807<!-- /const -->. This supplies the lower estimate in [`finite_certificate`](../../lean/LocalCubes/Orbit.lean), giving a ceiling of <!-- const:DSTAR_CEILING -->0.875172475<!-- /const -->. Using each packing at every cutoff gives the stronger result in `envelope_certificate`.

## Reproduction details

| Quantity | Value |
|---|---:|
| Earlier finite limsup ceiling | <!-- const:PRIOR_BENCHMARK_9DP -->0.886144971<!-- /const --> |
| Bits in the power-of-two scale | <!-- const:SCALE_BITS -->128<!-- /const --> |
| Harmonic four-vertex rows | <!-- const:DELTA_EDGES -->81489<!-- /const --> |
| Harmonic rows with more than two pairs | <!-- const:DELTA_MULTIS -->2829<!-- /const --> |
| Distinct harmonic vertices | <!-- const:DELTA_ACTIVE_VERTS -->89076<!-- /const --> |
| Distinct ordinary four-vertex rows | <!-- const:DSTAR_UNIQUE_EDGES -->199424<!-- /const --> |
| Distinct ordinary rows with more than two pairs | <!-- const:DSTAR_UNIQUE_MULTIS -->3397<!-- /const --> |
| Weighted entries across ordinary blocks | <!-- const:DSTAR_TOTAL_ENTRIES -->365875<!-- /const --> |
| Final integer omission bound | <!-- const:DSTAR_FINAL_TAU -->23072<!-- /const --> |
| Four-root collisions through 50 | <!-- const:W1_E50 -->12<!-- /const --> |
| Four-root collisions through 100 | <!-- const:W1_E100 -->45<!-- /const --> |
| Primitive four-root collisions through 100 | <!-- const:W1_E100_PRIM -->27<!-- /const --> |
| Euler parameter triples tested | <!-- const:W1_EULER_CHECKED -->1373<!-- /const --> |
| SHA-256 of `cert_delta.tsv.gz` | <!-- const:DELTA_CERT_SHA256 -->817d2cb359c2ab28a6e825191c42654901dc7d5d5eee838e8db8b35c0ce35132<!-- /const --> |
| SHA-256 of `cert_dstar.tsv.gz` | <!-- const:DSTAR_CERT_SHA256 -->8f9343bab113673dbd2cc05f0c720e930e082736d5d1673d534a807ed4de8bf0<!-- /const --> |

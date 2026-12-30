# A single Sidon set of cubes from successive finite choices

**Claim in prose, pending independent review.** There is a set $A\subset\mathbf N_{>0}$ on which all sums of two cubes are distinct up to order, with
$$
 |A\cap [s,2s)|\asymp \frac{s^{8/9}}{(\log s)^{2/3}}\qquad(s\to\infty).
$$
The exponent remains $8/9$, and the construction has density zero. This does not decide either part of Erdős #1206.

[Davis and Codex](https://itsdavis.com/solved-conjectures/results/erdos-1206-sidon-cubes/infinite/) use affine phases to select one sequence. [Koch, version 2, §§2–3](https://zenodo.org/records/25694385) obtains $s^{8/9}/\log s$ using moving phases and a sharper count. We use these inputs with a larger preliminary sample. The extra factor $(\log s)^{1/3}$ comes from choosing roots one band at a time by [Lee and Lefmann, Theorem 6](https://arxiv.org/pdf/1602.03569). For each earlier band a sparse random sample of pairs controls the number of restrictions passed to every later band. This is needed because an independence bound on the union of the bands need not fill each one.

## 1. Bands and preliminary sample

Write a collision as $z^3+w^3=x^3+y^3$ with $0<z<x\le y<w$. The double case $x=y$ can be removed at negligible cost below. Let
$$
 b=3/2,\quad X_j=b^j,\quad I_j=[X_j,11X_j/10)\cap\mathbf N,
 \quad \delta=1/10000,\quad a=1/9-\delta,\quad \eta=1/100 .
$$
Use indices $j\ge2$. For $w\in I_j$, write $X=X_j$. Since $w/y<2^{1/3}<15/11$, any collision on these bands has $y\in I_j$. For $x\in I_k$ put $Y=X_k,\ \lambda=Y/X$. Define
$$
 T_j=X^\delta,\quad M_j=X^{1-a}/j,\quad h_j=j^{1/3}/T_j,\quad
 t_j=\lfloor M_j h_j\rfloor .
$$
In particular $M_j h_j=X^{8/9}j^{-2/3}$. A strict collision is called near if $z,x\in I_k,\ y,w\in I_j,\ (1-\eta)j\le k\le j$.

First remove roots in $I_k$ whose number of incident near collisions exceeds
$$
                  Y^{1/3+1/100} k^6 . \tag{1}
$$
Estimate (C) in [the counting argument](counting.md) bounds the number with largest band k by $O(Y^{4/3}k^2)$. With smaller band k and largest band j the bound is $O(Y^{4/3}\lambda^{-1/3}j^2)$. Since $k\le j\le k/(1-\eta)$ gives $\lambda^{-1/3}\le Y^{\eta/(3(1-\eta))}$, even after summing over $O(k)$ indices the cutoff (1) discards $o(Y)$ roots.

Choose independent uniform $\alpha,\beta$ on the circle. Subject each remaining root $n\in I_i$ to two tests
$$
 \|\alpha n^3+\beta-\tfrac18\log i\|_{\mathbf R/\mathbf Z}<1/(200i),
 \qquad \text{an independent Bernoulli trial of mean } X_i^{-a}.
$$
All Bernoulli trials are independent of the phases. The two phase variables for distinct roots are independent by surjectivity of the integral torus map of nonzero determinant. The provisional counts in $I_j$ are therefore $\asymp M_j$ almost surely for all sufficiently large j, by the pairwise variance estimate, Chebyshev and Borel–Cantelli.

Discard w from any surviving double collision or any surviving collision with $z<X^{1/5}$. The expected respective losses are at most
$$
 X^{1-2a+o(1)},\qquad X^{-2a+o(1)}
       \sum_{z<X^{1/5},\,x<2X}(zx)^{-a}
 \ll X^{(6/5)(1-a)-2a+o(1)} .
$$
For doubles choose y and use divisors of $2y^3$ to complete the pair z,w. Otherwise use the two-root completion bound in [the counting argument](counting.md). Both powers are strictly less than $1-a$, so the losses are $o(M_j)$ almost surely by Markov and summability.

For every other surviving edge let $z\in I_l$, so $l\ge j/6$ for large j. Adding and subtracting the four phase inequalities cancels $\alpha,\beta$ and gives
$$
 0\le \log(k/l) < 8(6+6+1+1)/(200j) <1/j.
$$
There is no wraparound since $\log(6)/8<1/2$. As $\log(k/l)\ge(k-l)/j$, we have $l=k$. Thus every remaining edge is internal to one band or splits into two roots in each of two bands.

## 2. Simultaneous bounds on surviving edges

For each $k\le j$ count strict provisional edges with $z,x\in I_k,\ z\ge X^{1/5},\ y,w\in I_j$. Almost surely for all large j and all k this count is
$$
 \ll M_j T_j^3\,\lambda^{7/9+2\delta} + X^{8/9-1/100}. \tag{2}
$$
Here and below the implicit constants are uniform. We include the variance details to justify the simultaneous assertion.

As in Koch, replace each phase indicator for z,x,y at offset u by
$P(u)=2|j^{-1}\sum_{r=1}^j e^{2\pi iru}|^2$.
This is bounded by 2 and is at least 1 for $\|u\|\le6/(200j)$, by taking real parts. Ignore the phase of w. Let $Z=\sum_e Z_e$ be the sum of products of these three polynomials and the four Bernoulli indicators over eligible deterministic edges. By Fourier expansion the mean phase product is $(2/j)^3$ unless a nonzero frequency triple of size at most j gives $h_1z^3+h_2x^3+h_3y^3=0$. By (F) of [the counting argument](counting.md), there are at most $X^{1+o(1)}$ exceptional edges in total. Using $Y\gg X^{1/5}$, their expected contribution is $\ll X^{1-(12/5)a+o(1)}$. For the rest, (C) gives
$$
 \mathbf E Z\ll X^{4/3}\lambda j^2 j^{-3} X^{-2a}Y^{-2a}
         + X^{1-(12/5)a+o(1)}
 = O(M_j T_j^3 \lambda^{7/9+2\delta})+X^{1-(12/5)a+o(1)} .
$$

For each edge e only $X^{1+o(1)}$ edges f share a root or have a nonconstant Fourier term opposite to one from e. For the latter bound, use (F) on the first frequency coordinate and sum over $O(j^6)$ pairs of triples. All other covariances vanish by independence and Fourier orthogonality. At most $X^{o(1)}$ edges share two or more roots with e, and for each $\mathbf E[Z_e Z_f]\le 8\mathbf E Z_e$. The other dependent edges require at least three new Bernoulli trials, one at scale X and two at scales $\gg X^{1/5}$. Thus
$$
 \operatorname{Var} Z\ll (\mathbf E Z) X^{1-(7/5)a+o(1)} .
$$
The mean exponent is at most $8/9+4\delta$, and
$$
 8/9+4\delta+1-(7/5)a <2(8/9-1/100).
$$
Chebyshev at deviation $X^{8/9-1/100}$, summed over the $O(j)$ choices of k and all j, proves (2).

If $k<(1-\eta)j$, then $\lambda<X^{-\eta}$, so even summing (2) over these k costs $o(M_j)$ since $3\delta<\eta(7/9+2\delta)$. Discard w from each such edge. For near edges the error in (2) is absorbed by the first term, since $8/9-1/100<8/9+4\delta-\eta(7/9+2\delta)$. Hence the number $E_{jk}$ of remaining edges for a near pair satisfies
$$
                  E_{jk}\ll M_j T_j^3\lambda^{7/9+2\delta}. \tag{3}
$$

## 3. Removing short cycles

The next step needs linearity (any two edges meet in at most one vertex) and no Berge cycles of lengths three and four. A Berge cycle of length r has distinct edges $e_1,\ldots,e_r$ and distinct vertices $v_i\in e_i\cap e_{i+1}$ cyclically. First kill all pairs meeting in at least two vertices. In the linear graph kill all loose triangles and quadrilaterals, where cyclic neighbors meet once with distinct intersections and all other edges are disjoint. This suffices since a linear Berge triangle is loose and a chord of a linear Berge quadrilateral creates a triangle, since a chord intersection coinciding with a neighboring intersection would force two neighboring intersections to coincide by linearity.

Here are bounds before the random tests. For any one of these configurations with maximum band j, all its bands have indices at least $(1-\eta)^4 j$, by traversing at most four near edges. Every vertex therefore survives the independent trials with probability at most $X^{-a(1-\eta)^4}$. Ignoring phase tests gives an upper bound. Let $d_0=1/3+1/100$. From (1) a vertex lies in at most $X^{d_0+o(1)}$ near edges. An overlap pair can be specified by one vertex, an edge through it, and an edge through two of the first edge's vertices. The last choice costs $X^{o(1)}$ by the two-root bound. Distinct overlap edges use at least five vertices. Thus the expected number of surviving overlap pairs is at most
$$
                   X^{1+d_0-5a(1-\eta)^4+o(1)}.
$$
For loose cycles of length $r=3,4$, start at one intersection, choose $r-1$ successive edges through the current vertex and then close using two specified vertices. There are $3r$ distinct vertices, giving expectation at most
$$
                   X^{1+(r-1)d_0-3ra(1-\eta)^4+o(1)} .
$$
All three exponents are below $1-a$. Markov and Borel–Cantelli allow deletion of one vertex **in the largest band** of each counted configuration at cost $o(M_j)$ there. One may count all loose cycles before deleting overlaps. Deletion creates no new configuration.

Fix a realization of all the preceding assertions and omit finitely many initial bands. We have sets $V_j\subset I_j$ of size $\asymp M_j$, only near edges as above, (3), and girth at least five. All constants in what follows are independent of j.

## 4. Controlling restrictions on future bands

For each k build a graph $F_k$ on $V_k$ from some of the smaller pairs of future edges (those with $j>k$). We require
$$
 |F_k|\ll M_k T_k k^{2/3}, \tag{4}
$$
and, for every $F_k$-independent $S\subset V_k,\ |S|\le t_k$, at most
$$
 B_{jk}=M_j T_j^3 h_k^2\lambda^{4/9+2\delta} \tag{5}
$$
edges to $V_j$ with smaller pair contained in S, for every future j. Only $k<j\le k/(1-\eta)$ matter.

Independently mark the smaller pair of each edge to j with probability
$$
                    q_{jk}=\min(1,4k t_k/B_{jk}).
$$
No two such pairs agree by linearity. For fixed S and j violating the bound in (5), the probability that S avoids all marks is at most $\exp(-4kt_k)$, including when the probability of marking is one. There are at most $(1+|V_k|)^{t_k}\le\exp(2kt_k)$ candidate sets and $O(k)$ future bands. Thus the probability that any offending S escapes tends to zero. On the other hand, (3) gives
$$
 \mathbf E|F_k|\ll\sum_{j>k} k t_k h_k^{-2}\lambda^{1/3}
     \ll M_k T_k k^{2/3},
$$
by a geometric series. Markov's inequality at twice this upper bound gives a simultaneous choice satisfying (4) and (5). Fix such a graph separately for every sufficiently large k. Only finitely many future bands are involved in each choice.

## 5. Selecting in increasing order

Suppose $S_k$ has been chosen for each earlier band, of size at most $t_k$ and independent in $F_k$. On $V_j$ retain all internal four-edges and impose two types of forbidden pairs. Take $F_j$ and also the larger pair of every edge from an earlier band k whose smaller pair lies in $S_k$. By (4) and (5) there are
$$
 \ll M_j T_j j^{2/3}+\sum_{k<j} M_j T_j^3 h_k^2\lambda^{4/9+2\delta}
 \ll M_j T_j j^{2/3}
$$
pairs, using $T_k=T_j\lambda^\delta$ and $\sum_{k<j}\lambda^{4/9}\ll1$. There are $O(M_j T_j^3)$ four-edges by (3). Every edge of the mixed hypergraph is a subset of a distinct original edge. Hence linearity is preserved and any Berge cycle would lift to one on the original vertices.

[Lee and Lefmann, Theorem 6](https://arxiv.org/pdf/1602.03569#page=2) applies with uniformity bound four and parameter $T=C T_j$ for a sufficiently large fixed C. Indeed the graph is linear with no three- or four-cycles of pairs. Average degrees for sizes two, three and four are at most $T(\log T)^{2/3},0,T^3$ respectively, since $\log T_j=\delta j\log b$. The theorem supplies an independent set of size
$$
                  \gg |V_j|(\log T)^{1/3}/T \gg M_j h_j.
$$
Trim it to between $c t_j$ and $t_j$ points for a fixed sufficiently small positive c. This maintains independence in $F_j$. Proceed by induction, beginning beyond all omitted bands.

The union A contains no collision. An internal collision was excluded when its band was chosen, and for every collision between two bands the later choice forbids the larger pair whenever the smaller pair was chosen. Every sufficiently large $[s,2s)$ contains an entire band by taking the first $X_j\ge s$, since $11b/10<2$. It meets only a bounded number of comparable bands. This proves the claimed two-sided estimate.

## Finite checks and scope

The deterministic verifier checks rational exponents and separation inequalities, with minimum slack <!-- const:margin -->11791/4500000<!-- /const --> in the specified list. It checks all three conics for the <!-- const:edges -->590<!-- /const --> strict collisions through 512 and the one-fraction bound on <!-- const:fractions -->50398<!-- /const --> reduced inputs. The marking calculation uses an eight-cycle with edges numbered 0 through 7 in cyclic order. Even and odd edges stand for two different future bands. A set of at most four vertices may contain at most one pair of either color. Exactly <!-- const:masks -->65<!-- /const --> marking masks enforce this for every independent set of that size or smaller. At least four marks are necessary since each two antipodal edges must see a mark on their four vertices. Marking 0,2,3,5 suffices. The negative control removes one mark from a minimum solution.

These checks do not prove the mean-value estimates, probabilistic limits or the independence theorem. This packet contains a mathematical argument and calibrations only. Its claim is separate from the [Lean results](../../lean/README.md).

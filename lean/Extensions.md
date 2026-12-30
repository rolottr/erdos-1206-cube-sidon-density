# Algebraic loci and polynomial phase filters

These are mathematical deductions in prose. The [Lean project](README.md) checks the elementary counting and thinning results used here. It does not formalize algebraic geometry, the projective curve bound, or equidistribution.

## A. Any fixed proper algebraic locus is avoidable

Let $X\subset\mathbf P^3_{\mathbf Q}$ be the surface
$z^3+w^3=x^3+y^3$. A collision means an integral solution with $0<z<x\le y<w$.
For a proper Zariski closed subset $Y\subsetneq X$, any set A of positive lower density contains a subset B of positive lower density having no collision whose projective point lies in Y. The same choice of B can exclude any prescribed compact subinterval of $(1,\infty)$ in all three ratios of the [thinning theorem](LocalCubes/Thin.lean).

**Proof.** The surface is smooth by the four partial derivatives, hence geometrically integral (distinct hypersurface components in projective three-space would intersect). Thus Y has only finitely many curve and point components. A geometric component not fixed by Galois has its rational points in its intersection with a distinct conjugate, hence only finitely many. We treat geometrically integral curves defined over $\mathbf Q$.

For each curve of degree $d\ge3$, [Walsh, Theorem 1.1](https://arxiv.org/pdf/1308.0574) bounds rational points of primitive height at most H by $O_d(H^{2/d})$ in this fixed ambient dimension. For an ordered collision, the height of its positive primitive representative is its largest coordinate w. Summing $1/w$ over dyadic height shells therefore costs $O_d(\sum_{j\ge0}2^{-j/3})$. Isolated points contribute a finite sum. For each of these primitive collisions forbid the pair of its smallest and largest roots at every dilation. A finite list can instead be included in the compact ratio step below, or the exceptional sequence can be padded with pairs $(1,2^{i+1})$.

There are just three rational lines on X. To see this, restrict the four coordinates to a line, so they are rational binary linear forms spanning a two-dimensional space. Cubes of at most four pairwise nonproportional nonzero linear forms are linearly independent. After a rational change of coordinates this is the Vandermonde determinant on their slopes. Thus each nonzero proportionality class in the signed cube identity has at least two members. There must be two classes of two, with no zero forms. Over the rationals a cube root of 1 is 1, so the three possibilities are
$$
(z=x,\ w=y),\qquad (z=y,\ w=x),\qquad (z=-w,\ x=-y).
$$
No line contains an ordered collision.

An integral conic lies in a rational plane. The plane section has degree three, so dividing its equation by that of the conic gives a rational residual line. A plane through the first, second or third line above imposes a linear relation on, respectively,
$$
(x-z,w-y),\qquad(y-z,w-x),\qquad(x+y,z+w).
$$
At ordered collisions both entries are positive and the first exceeds the second. Indeed
$(x-z)/(w-y)=(w^2+wy+y^2)/(x^2+xz+z^2)>1$, and each pair has the same difference $x+y-z-w$.
Consequently each conic containing collisions fixes one ratio strictly above 1. Choose K large enough that all these finitely many values and the prescribed compact interval lie in $[1+1/K,K]$. Apply **thin_with_exceptions** with this K and the summable sequence just obtained. Every integral quadruple representing a primitive point is a positive integer dilation of that representative. This proves the assertion.

**Scope for Euler-type parametrizations.** Any finite list of quadruples of homogeneous binary forms of common degree, satisfying the cubic identity identically, has image in a finite union of projective curves and points. This includes every integer dilation and primitive normalization of nonzero values. It includes a permutation or a sign convention by taking a finite union of the relevant transforms that give the stated identity. For a single binary family one can dispense with Walsh. Cancel polynomial common factors over $\mathbf Q$ and clear denominators. In remaining degree $d\ge3$, the four forms have no common projective zero. On coprime inputs $(a,b)$ their integer gcd is bounded. Bézout identities on both affine charts show that it divides fixed nonzero integer multiples of powers of $a$ and of $b$. Compactness on $\max(|a|,|b|)=1$ bounds their maximum absolute value away from zero. The primitive height is therefore $\gg\max(|a|,|b|)^d$, whose reciprocal is summable over these inputs. Degrees zero, one and two give points, lines or conics, as above. This argument makes no assertion about parametrizations with **two independent rational parameters** that dominate the surface. Two homogeneous integer arguments give only one projective parameter.

**Consequence.** If the infinite positive-density question has a negative answer, every positive-lower-density set must produce a Zariski-dense set of collision shapes even after restricting to the endpoint regimes for each fixed K. More precisely, the primitive heights of these shapes outside any fixed Y must have divergent reciprocal sum. Otherwise one could include them in the summable exceptions, run the argument above also excluding Y, and obtain a positive-lower-density cube-Sidon subset. Here one discards zero first. Any nontrivial equality of two pair sums can be sorted into the stated order, including a possible repeated middle root.

## B. Open polynomial phase cells have many collisions

Fix a finite vector P of real polynomials, an open set V of the corresponding torus, and a progression $n\equiv r_0\bmod q_0$, $q_0\ge1$. Suppose
$$
 E=\{n\ge1:n\equiv r_0\bmod q_0,\ P(n)\bmod1\in V\}
$$
is nonempty. For any fixed $h\ge1$, there are $\gg_{E,h} N\log N$ distinct strict collisions in $E\cap(N,(1+1/h)N]$ for all sufficiently large N. Even after deleting an arbitrary $o(N)$ roots in this window the number of remaining collisions divided by N tends to infinity. Both statements persist when avoiding any fixed proper projective Y and any fixed compact ratio interval as in A.

**Phase coordinates.** Take $n_0\in E$. Clear rational denominators in the nonconstant coefficients of P in a rational basis containing 1. On $n\equiv n_0\bmod q$, for a suitable multiple q of $q_0$, the rational parts are constant modulo one. The remaining phases are integer linear combinations of
$\alpha_\ell n^d$, $1\le d\le D$, with $1,\alpha_1,\ldots,\alpha_b$ rationally independent. Indeed the irrational basis elements can all be divided by the common denominator. The inverse image of V in this latter torus, accounting for the constant translation, is open and contains the point for $n_0$. Fix a rational point $\xi=(\xi_{\ell d})$ in it and an open sup-norm ball of radius $\rho>0$ about $\xi$ still in it. The zero-dimensional case simply imposes no phase conditions. Choose m divisible by q and the denominators of $\xi$. Take t in the residue $n_0\bmod m$.

**Parameter boxes.** Use the [four binary forms](../packets/1206-local/proof.md) $F_\nu(Q,R)$ in the order $z,x,y,w$, with $Q=ei+1,\ R=mj$. Increase h if needed, which only shrinks the window. We have $v,u\equiv1\bmod m$, so every $tF_\nu\equiv n_0\bmod m$. Let $B=2^a$ with $N^{1/8}\le B\le N^{1/4}$. Select one fixed open rectangular box in the variables
$(i/B,j/B,t B^2/N)$ with compact closure in $1<i/B<2,\ 0<j/B<1,\ 0<t B^2/N$.
We can ensure all four outputs divided by N lie strictly inside $(1,1+1/h)$ for every large B. At the scaled point $i/B=3/2,\ j/B=1/2$, the limiting forms are positive and the largest is at most $1+1/(2h)$ times the smallest. This follows from the width estimate and $Q/B\to3e/2,\ R/B=m/2$, or by direct substitution. Pick the third coordinate between the reciprocal of the smallest limiting value and $1+1/h$ divided by the largest. Continuity supplies the box. It has $\asymp N$ lattice points with the chosen t residue and every side length tends to infinity uniformly in these scales.

**Equidistribution.** In each box consider the torus coordinates
$$
   \alpha_\ell t^d Q^a R^{2d-a}\pmod 1,\qquad
   1\le\ell\le b,\quad 1\le d\le D,\quad 0\le a\le 2d .
$$
They approach joint Haar distribution, also after any fixed consistent residue restrictions on the three input variables. For every nonzero integer frequency the highest total degree part has an irrational coefficient. The relevant monomials before substitution are distinct for distinct $(d,a)$, and a nonzero integer combination of the $\alpha_\ell$ is irrational. A diagonal affine substitution with nonzero integer slopes preserves this property. For clarity, the needed box form of Weyl's criterion follows by induction on total degree. A linear phase averages to zero by the geometric series in a coordinate with irrational coefficient. Otherwise difference along a variable occurring in a highest-degree irrational monomial. Every fixed nonzero step gives a polynomial one degree lower with an irrational coefficient of that degree. Cauchy–Schwarz applied to the mean of H fixed translates bounds the limiting squared mean by $1/H$ since all off-diagonal correlations vanish and boundary losses tend to zero. Let H grow. This argument works for arbitrary sequences of boxes with minimum side length tending to infinity. See also [Tao's notes on polynomial equidistribution](https://terrytao.wordpress.com/2010/03/28/254b-notes-1-equidistribution-of-polynomial-sequences-in-torii/).

Expanding the powers $F_\nu^d$ expresses all desired phases by one fixed integer matrix on these coordinates. Feed it $\xi_{\ell d}$ at $a=2d$ and zero at all other a. The output on each of the four roots is $\xi$, since the coefficient of $Q^{2d}$ is $v^d$ or $u^d$, both 1 modulo m. Thus some fixed open rectangle of positive volume, with boundary of measure zero, gives the required four phase conditions.

**Coprimality.** Impose $\gcd(Q,j)=1$ first at primes at most L. The surviving fraction is asymptotically multiplied by $\prod_{p\le L,\ p\nmid e}(1-p^{-2})$, bounded below independently of L, by the residue version above and CRT. The pairs lost at larger primes are at most $\sum_{L<p\le B}2B^2/p^2$ by [the grid estimate](LocalCubes/Grid.lean). After including t this costs $O(N/L)$. Fix L sufficiently large before letting N grow. The resulting $\gg N$ points at each scale give distinct collisions across all scales by the recovery argument. There are $\gg\log N$ scales.

**Arbitrary sublinear deletions.** For the stronger robustness conclusion, use a different order of limits. Take any finite number of sufficiently large dyadic scales B, independently of N. Each has $\gg B^2$ coprime pairs in the first two intervals of the box by the same finite sieve and tail bound. Fix each such shape. As t runs through its progression in the third interval, the coordinates $\alpha_\ell t^d$ alone equidistribute. Multiplication by the respective integers $F_\nu^d$ maps their torus into a fourfold product, with the diagonal $\xi$ in the image. The Haar probability of the preimage of the product ball of radius $\rho$ is bounded below **uniformly** over the shapes. Partition the ambient product into a fixed number J of sets of diameter less than $\rho$. One has image measure at least $1/J$. Translate by an image point of that cell to put the cell's intersection with the image inside the ball around the diagonal target. Translation preserves image Haar measure. Equidistribution gives the lower bound in the limit for this open preimage.

Each shape therefore gives $\gg N/B^2$ collisions in the limit with a uniform implied constant. Each deletion spoils at most four t values per shape, as in the Lean deletion lemma. For finitely many fixed scales this costs $o(N)$ in total. The lower limit of the surviving count divided by N is at least a fixed positive multiple of the number of chosen scales. That number was arbitrary.

Finally, increase h until $(1+1/h)^2<1+1/K$ with K large enough for the compact ratio interval and all conics in Y. All ratios in this narrower window are at most $(w/z)^2$. The other components of Y cost at most $O(N)$ dilations by reciprocal summability. This preserves both conclusions.

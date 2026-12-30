# The effect of primitive normalization in Euler's family

The [thinning theorem](../../lean/LocalCubes/Tail.lean) removes all dilations of any family with finite sum of reciprocal primitive heights. Here we locate a threshold for this test on a full rational chart of the cubic surface. Divergence at the threshold is compatible with a simple congruence obstruction. These are partial results for #1206.

## Coordinates

For $0<z<x\le y<w,\ z^3+w^3=x^3+y^3$, write $P=x+y$, $A=(w+z)/P,\ D=(w-z)/P,\ E=(y-x)/P$. Then $0<A<1$, since $x-z>w-y$ by factoring the difference of cubes. Also $A^3+3AD^2=1+3E^2$. Put
$$
 v=\frac{1-A^3}{3(D+AE)},\qquad u=A^2+3vE.
$$
Substitution gives $u^2+3v^2=A$, so $0<u,v<1$.
Write $u=U/H,\ v=V/H$ with $\gcd(U,V,H)=1$ and $H>0$. Put $L=U^2+3V^2$. The [Euler parametrization as recorded in *On Hunting for Taxicab Numbers*, p. 5](https://www.researchgate.net/publication/1910278_On_Hunting_for_Taxicab_Numbers) becomes
$$
 Z=H((U+3V)L-H^3),\quad W=H(H^3-(U-3V)L),
 \qquad X=L^2+(3V-U)H^3,\quad Y=(U+3V)H^3-L^2.
$$
It satisfies $Z^3+W^3=X^3+Y^3$. The output has $X+Y=6VH^3$ and the same A, D, E as above, by $u-A^2=3vE$ and $1-uA=3vD$. Conversely any ordered output recovers these parameters by the same formulas. Thus each ordered primitive solution has unique inputs in this convention. Its height w is $W/G$, where $G=\gcd(Z,X,Y,W)$. In particular
$$
 3VH^3/G \le w < 6VH^3/G .
$$
There are three homogeneous integer parameters here. The binary-form argument for curves does not cover the whole chart.

## Content and a summable range

Put $s=\gcd(V,H^3-U^3)$, $d=\gcd(H,L)$, $g=\gcd(H^2,L)$. Then
$$
       sdg\mid G\mid 6sdg,\qquad d^2\mid G .
$$
Indeed $(s,H)=(g,V)=1$ by input primitivity. Both $dg$ and s divide all four forms, the latter by reducing $V=0,\ H^3=U^3$ modulo s. The two pair sums give $G\mid 6VHg$. At primes dividing V but not H use also $W/H\equiv H^3-U^3\bmod V$, replacing V by s in this bound at those primes. At primes dividing H and V one has $p\nmid X$. At a prime dividing H but not V write $\alpha=\nu_p H,\ \beta=\nu_p L$. If $\beta\ge\alpha$, d has the same valuation as H. Otherwise X has valuation $2\beta$ because $2\beta<3\alpha$, giving exactly the valuation of $dg$. This proves both divisibilities.

**Claim.** All ordered primitive outputs satisfying
$$
       G\le H^2/(1+\log H)^{20}
$$
have finite reciprocal height sum. This includes, up to finitely many inputs, $G\le H^{2-\epsilon}$ for each fixed $\epsilon>0$.

**Proof.** Work in $B\le H<2B$ for B a power of two and set $J=1+\log B$. For fixed H and $1\le V\le H$, group inputs by $s\mid V,\ g\mid H^2$. Then $d=(g,H)$. In each nonempty group the content cutoff implies $d\le 2B/J^{10}$ and $sdg\le4B^2/J^{20}$. The conditions
$$
   U^3\equiv H^3\bmod s,\qquad U^2\equiv-3V^2\bmod g
$$
restrict U to at most $2\cdot 3^{\omega(s)}2^{\omega(g)}$ classes modulo sg. Here $\omega$ counts distinct primes. For the cubic, H is a unit modulo s, and there are at most three cube roots of unity modulo each prime power, by cyclicity at odd primes and the order of the unit group at 2. For the quadratic, V is a unit modulo g. There are at most two roots at each odd prime power by simple lifting away from 3, with just one root at 3 and none modulo 9. There are at most four at a power of 2 by the unit group structure.

Each class contains at most $2B/(sg)+1$ inputs. Its total reciprocal height cost is
$$
 \ll \frac{sdg}{VB^3}\left(\frac{2B}{sg}+1\right)
 \ll \frac{1}{VBJ^{10}}.
$$
For $\tau_k$ counting ordered k-factor decompositions, prime-power comparison gives
$$
 \sum_{g\mid H^2}2^{\omega(g)}\le\tau_5(H),\qquad
 \sum_{s\mid V}3^{\omega(s)}\le\tau_4(V)
$$
since the local factors $4e+1,\ 3e+1$ are bounded by $\binom{e+4}{4},\binom{e+3}{3}$. Summing over tuples gives
$\sum_{H<2B}\tau_5(H)\ll BJ^4$ and $\sum_{V\le 2B}\tau_4(V)/V\ll J^4$ by the harmonic sum bound. The shell costs $O(J^{-2})$, summable over dyadic B.

In particular any positive-lower-density set retains positive lower density after thinning to avoid every dilation from this range. By the same theorem one may simultaneously omit every prescribed compact gap ratio range. The numerical log exponent is only a sufficient choice.

## The power two is sharp for this summability test

Consider positive integers $a,b,c,d_0$ with
$$
 H=a^2+3b^2,\quad J_0=c^2+3d_0^2,\quad U=ac-3bd_0,\quad V=ad_0+bc.
$$
Thus $L=HJ_0$. Impose
$$
 (a,b)=(H,J_0)=(V,H^3-U^3)=1
$$
where parentheses on pairs denote gcd. Impose $(a,b,c,d_0)\equiv(1,0,1,1)\bmod 2$ and $(1,0,0,1)\bmod 3$. For each prime dividing H, multiplication by the adjugate matrix for $c+d_0\sqrt{-3}$ shows that simultaneous vanishing of U and V would imply vanishing of a and b. Thus the input is primitive, $s=1,\ d=g=H$, and $H^2\mid G\mid6H^2$. The residue conditions make W odd and nonzero modulo 3, hence $G=H^2$.

There is an open real box in the four variables in which $1<H<2$ and the outputs are strictly ordered and positive. For example start at $1<a<\sqrt2,\ b=0,\ c/a=10/19,\ d_0/a=7/19$, which gives the shape $(1,9,10,12)$. Move slightly into $b>0$ and use continuity. Dilate this fixed box by T. The gcd and residue restrictions retain $\gg T^4$ integer inputs for large T. Here are details of the sieve.

Each gcd involves two relatively prime polynomials over $\mathbf Q$. For the third pair the bilinear polynomial $ad_0+bc$ is irreducible by viewing it as a primitive linear polynomial in $d_0$, and at $a=1,b=c=d_0=0$ the second polynomial is nonzero. For primes other than 2 and 3, the tuple $(1,0,0,1)$ avoids all three simultaneous vanishings. The prescribed residues also avoid them at 2 and 3.
For each pair $F_1,F_2$ make an integral unimodular change of variables so that the leading coefficient of $F_1$ in the last variable is a nonzero constant, by taking a primitive direction where its leading form is nonzero. The resultant in that variable is a nonzero polynomial in the first three variables. Except at finitely many primes, common zeros modulo p require a zero of this resultant, and then there are boundedly many last coordinates. The elementary polynomial root bound gives $O(p^2)$ bad residue vectors out of $p^4$. Thus the finite CRT sieve has limiting density bounded below independently of its cutoff. For primes $L_0<p\le T$, this loses at most $O(T^4/L_0)$ more tuples. For $p>T$, a nonzero resultant value of size $O(T^{O(1)})$ has boundedly many such prime divisors, each permitting $O(1)$ last coordinates in the box. Exact resultant zeros cost $O(T^2)$ first triples and $O(T)$ choices each. The large-prime loss is $O(T^3)$. Take $L_0$ sufficiently large first.

These inputs give distinct primitive outputs. Recover U,V,H by inversion. Since $(V,H)=1$ and $aV-bU=Hd_0$, two possible pairs would satisfy $H\mid ab'-a'b$. Their determinant has magnitude at most $H/\sqrt3$ by the Euclidean area bound after multiplying second coordinates by $\sqrt3$. Hence it vanishes. Positivity and the common norm fix a,b and then c and $d_0$. For T running through powers of two the H intervals are disjoint, and $w<6H^2<24T^4$. Each shell therefore contributes a fixed positive amount to the reciprocal sum. The box can equally be taken inside any nonempty open patch of strictly ordered positive real shapes by the inverse formulas. In particular these critical shapes are Zariski dense.

**Divergence does not suffice.** At $G=H^2$, the primitive sum $x+y=6VH$ is divisible by 3. So the progression $1\bmod 3$ avoids every dilation. More generally, if $G/H^2=n/d'$ in lowest terms, a dilation entirely in a single nonzero class modulo a prime $p\ge5$ forces $p\mid n$. Otherwise $n(x+y)=6d'VH$ makes $H,V,d'$ units modulo p, and $Gd'=nH^2$ makes G a unit. The equality of the pair sums modulo p gives $L=H^2$, and $W=Z$ gives $H^3=UL$. Thus $U=H$, forcing $3V^2=0$, a contradiction. A fixed bound on the reduced numerator therefore also gives an avoidable family, by choosing a larger prime. Neither restriction holds uniformly on the full surface.

## Finite calibration

The verifier runs through all <!-- const:total -->61056<!-- /const --> primitive triples with $1\le U,V\le H\le60$, including <!-- const:ordered -->2749<!-- /const --> ordered outputs. It checks inversion, the cubic equation, the two content bounds and the necessary condition at six primes. It finds <!-- const:chart -->90<!-- /const --> ordered examples of the quadratic norm substitution with $1\le a,b,c,d_0\le19$, the three gcd conditions and exact $G=H^2$, testing uniqueness without requiring the sufficient CRT classes. It also checks selected large inputs and five specified collisions. The sieve, summation and density deductions are prose arguments.

## A stronger restriction using just the top pair

For a prime $p\ge5$ with $p\equiv2\bmod3$, it suffices that the two largest roots have the same nonzero residue after dilation. This makes the multiplier a unit. Before dilation $w\equiv y$, so $z\equiv x$ by injectivity of cubing. Write
$$
 P_1=w^2-wz+z^2,\qquad P_2=y^2-yx+x^2.
$$
Then $P_1L=P_2H^2$ by the two pair sums and equality of cubes. Substitution gives
$$
 nP_1^2\big(P_1(w-z)+P_2(y-x)\big)=2d'H^2(P_1^3-P_2^3).
$$
Here $P_1\equiv P_2\ne0\bmod p$. Indeed if $P_1=0\bmod p$, cubing gives $w=-z\bmod p$, forcing $3w^2=0\bmod p$. Hence $n(w-z)=0\bmod p$. In the case $w=z\bmod p$ use the common-residue argument above.

The orientation in the coordinate formulas is essential. For example, $(6,551,3337,3342)$ has canonical $(U,V,H)=(568046,50595,619386)$ and $G/H^2=1740990815/36$. The numerator is a multiple of 5. The triple $(-2,3,6)$ gives the same roots after permutation with different content. Sorting its output without recomputing the parameters would invalidate the inference. Likewise $(2055,4904,13096,13305)$ has canonical ratio $109259038889/25$ with numerator divisible by 11.

This obstruction extends to arbitrary positive-lower-density sets A for every sufficiently large such prime. First discard multiples of p at a cost of at most $1/p$ in density. In the [thinning proof](../1206-thinning/proof.md) choose a largest bucket by the pair of the floor class and the residue modulo p. This loses at most a further fixed factor p. Roots in different bands are separated by a factor exceeding two. Since $w^3\le2y^3$, the two largest roots belong to one band. Thus all surviving collisions force p to divide the reduced numerator, even though no fixed residue class need have positive lower density in A.

The verifier checks the cleared identity and the two-largest-root implication on the ordered chart sample at the eligible primes among 5, 7, 11, 13, 17, 19. It also checks colored bucket selections at five primes, three band widths and four scales.

# Counting input for the band construction

We record a derivation of the particular bound needed in [the selection proof](proof.md). This is a weaker form of estimate (1) in [Koch, *Sidon cubes in every doubling interval*, version 2](https://zenodo.org/records/25694385). We use the three conics of [Davis and Codex](https://itsdavis.com/solved-conjectures/results/erdos-1206-sidon-cubes/two-small-roots/) and Koch's parity restriction at inert primes. A common denominator cutoff works here. The argument uses the two published estimates cited below.

Let $1\le Y\le X$, $\lambda=Y/X$. The number of
$$
 0<z<x<y<w,\quad z^3+w^3=x^3+y^3,\quad X\le w<2X,\quad x<2Y
$$
is
$$
 \ll X^{4/3}\lambda(\log(2X))^2. \tag{C}
$$

First suppose the four roots are relatively prime as a tuple. We have $y>w/2^{1/3}$ and $x^3>w^2$, the latter since $w^3-(w-1)^3\ge w^2$. Thus a nonempty range requires $\lambda\gg X^{-1/3}$. For $r=x+y-z-w$, factoring the equal differences gives
$$
 r(w^2+wy+y^2)=(x-z)(w^2+wy+y^2-x^2-xz-z^2)
 \ge (x-z)y(y-z)>0.
$$
Substitute $z\equiv x+y-w\bmod r$ to obtain $r\mid3(w-y)(w-x)(x+y)$. Reduce each of the following three fractions to $u_i/v_i$.
$$
 \frac{w-y}{x-z}, \qquad \frac{w-x}{y-z}, \qquad \frac{w+z}{y+x}.
$$
Each denominator minus numerator before reduction is r. The product of reducing gcds is at least $r/3$, by prime valuations. Consequently $v_1v_2v_3\le 3(x-z)(y-z)(y+x)/r\ll X^2$. Some $v_i\le V=C_0 X^{2/3}$. Factoring gives $u_1/v_1\ll\lambda^2$. Also $1-u_i/v_i\ll\lambda$ for the other two, since $r<x$ and for small $\lambda$ both initial denominators are $\gg X$. All reduced fractions are strictly between zero and one.

For the selected index write the original pair as $(gu,gv)$ and take $(M,N)$ respectively to be $(w+y,x+z),(w+x,y+z),(w-z,y-x)$. Then
$$
 3uM^2-3vN^2=(v^3-u^3)g^2.
$$
The three variables recover the roots and have gcd at most two, by doubling each root. The determinant has magnitude $9uv(v^3-u^3)$ and the gcd of the two-row minors divides nine by coprimality. With box sides $4X,4X,4X/v$, [Browning and Heath-Brown, Corollary 2](https://arxiv.org/pdf/math/0404456) bounds the count for a given fraction by
$$
 \ll \tau(uv(v^3-u^3))\left(1+\frac X{(uv^4(v-u))^{1/3}}\right).
$$
Here $\tau$ counts positive divisors. We apply the primitive estimate twice to allow the gcd two. For the second term bound the divisor weight by $X^{o(1)}$. One of $u,v-u$ is at most $C_1\lambda v$. At each v summing $[u(v-u)]^{-1/3}$ from the nearer endpoint costs $O(\lambda^{2/3}v^{1/3})$. Thus the total second term is $O(X^{1+o(1)}\lambda^{2/3})$, sufficient because $\lambda\gg X^{-1/3}$.

For the first term, the three fractions are also respectively the ratios
$$
 \frac{x^2+xz+z^2}{w^2+wy+y^2},\qquad
 \frac{y^2+yz+z^2}{w^2+wx+x^2},\qquad
 \frac{y^2-yx+x^2}{w^2-wz+z^2}.
$$
If a prime $p\equiv2\bmod3$ divides $s^2\pm st+t^2$, both s and t are multiples of p. This follows by cubing injectivity and then substitution, including at 2. Hence all such valuations of u and v are even.

Use the four forms $u,v,v-u,u^2+uv+v^2$, in the variables $(u,v)$ or $(v-u,v)$ as appropriate. These are fixed distinct primitive irreducible forms. Sum on a rectangle of side lengths $C_2\lambda V,V$, with the smaller coordinate first and a sufficiently large absolute constant. Its area is $O(\lambda X^{4/3})$. Take
$$
 F(a,b,c,d)=\tau(abcd)\mathbf1_{\nu_p(a),\nu_p(b)\ {\rm even\ for\ every}\ p\equiv2\bmod3}.
$$
Only positive arguments are needed, omitting zeros of the forms. Apply [de la Bretèche and Tenenbaum, Theorem 1.1, (1.11), and Proposition 1.3](https://tenenb.perso.math.cnrs.fr/PPP/NTFormesBinaires.pdf#page=3). Indeed, multiplicativity between vectors with coprime products and the standard divisor bounds give (1.1) with $A=2$ and $B=B_\epsilon$ for any sufficiently small positive $\epsilon$. In (1.7)–(1.8) take $\alpha=1,\ \delta=1/4$, since the shorter side is $\gg X^{1/3}$ and the longer is $O(X^{2/3})$. The constants depending on the forms are fixed. In (1.2) the coprimality condition ensures that the local maximum for a single prime argument equals the corresponding value of F.

Here are the first-order terms of the resulting Euler products. For $p>5$, outside any fixed exceptional primes, projective roots of different forms are disjoint. A projective root contributes $p-1$ nonzero vectors. Each such root therefore supplies $-1/p$ in (1.11) and $F(1,\ldots,p,\ldots,1)/p$ in Proposition 1.3, up to $O(p^{-2})$. Both prime cutoffs are comparable to V, so changing one to match the other costs a bounded factor. There are five roots at $p\equiv1\bmod3$, with weight two each. At $p\equiv2\bmod3$ the quadratic has no roots and the three weights are $0,0,2$. Thus by Mertens' theorem in arithmetic progressions the factor is
$$
 \ll \prod_{\substack{5<p\le V\\p\equiv1\bmod3}}(1+5/p)
     \prod_{\substack{5<p\le V\\p\equiv2\bmod3}}(1-1/p)
 \ll (\log(2X))^2 .
$$
This proves (C) for primitive tuples. A common divisor m replaces $X,Y$ by $X/m,Y/m$ with the same ratio. Only $m\le X,\ m\le Y$ can occur, since the smaller pair includes two distinct positive multiples. Sum over m using $\sum m^{-4/3}<\infty$.

## A uniform bound on frequency multiplicities

For the same ordered collisions with $w<2X$, any two roots leave $X^{o(1)}$ choices for the rest. The sum or positive difference of their cubes has $X^{o(1)}$ divisors, one of which is the sum or difference of the remaining two roots, leaving a quadratic equation. For any nonzero integer triple h of size $O(\log X)$ and integer L,
$$
 \#\{e:h_1z^3+h_2x^3+h_3y^3=L\}\le X^{1+o(1)}. \tag{F}
$$
We give details of Koch's elementary argument. One nonzero coefficient fixes one root, so choose a second freely. Otherwise fix the third variable, leaving $u a^3+v b^3=t$ with nonzero u and v. For $t=0$ the ratio is fixed, giving $O(X)$ pairs in total before completing the other roots, even if the remaining coefficient is zero.

For nonzero t order $a\ge b$, interchanging the coefficients as needed. Multiplying by $u|u|$ gives
$A^3+qB^3=T$, where $A=|u|a\ge B=b,\ q=u|u|v$, and $|T|\le X^{O(1)}$ whenever a solution exists. Divide out $\gcd(A,B)$ in $X^{o(1)}$ ways and rename the reduced data. Then B is a unit modulo $|T|$. The number of possible residues of $A/B$ is at most $3^{\omega(|T|)}|q|=X^{o(1)}$. Indeed, modulo $p^e\Vert T$, if $p^e\mid q$ use the trivial bound $p^e$. Otherwise $h=\nu_p(q)<e$ must be divisible by three. Dividing by the forced power of p leaves at most three unit cube roots modulo $p^{e-h}$ and at most $p^h$ lifts per root.

In one residue with $B\le B'<2B$, the determinant $AB'-A'B$ is a multiple of T. Factoring the difference of the cubes of $AB',A'B$, each base at least $BB'$, gives
$$
 3(BB')^2 |AB'-A'B| \le |T|(B'^3-B^3)
 \le 3|T|B'^2(B'-B) < 3|T|(BB')^2.
$$
Hence the reduced pairs agree. There are $O(\log X)$ dyadic intervals for B. This proves (F).

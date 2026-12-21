# Global parity change at a collision of the two degree-24 products

Use [CUBIC-LINE §1](CUBIC-LINE.md), equation (3), and [PENCIL-44](PENCIL-44.md). Count *unlabelled* real solutions, i.e. two distinct finite real product positions with real input pairs, modulo the two input swaps and the permutation of positions. For the square chart $\Phi$ of CUBIC-LINE this counts each general positive-$\kappa$ fiber divided by four. Give it the coefficient determinant sign on that chart. The four points have identical sign by the transformations
$$
         (N,K),\quad(-N,-K),\quad (tK,N/t),\quad(-tK,-N/t),
             \qquad t^2=\kappa .
$$
Each acts with determinant $+1$ at fixed spacing. Indeed these are two four-dimensional blocks, and the derivatives in $\kappa$ do not change the determinant of the full triangular matrix.

**Theorem.** There is a real open set of prescriptions of all centered coefficients other than $Y_3$ with a transverse crossing on that cubic line. The sum of signs over **all** unlabelled real solutions changes by exactly $1$ in absolute value. In particular the count is odd on one adjacent open set of general targets and even on the other. Both sets can be found arbitrarily close to the monomial by dilation. This is a global obstruction to a constant signed count or an invariant odd count on the full chart. It does not determine whether the integer signed count, or the number of real solutions, can ever be zero.

The wall is the Zariski closure $D$ of the image of the hyperplane $\kappa=0$. The map on that hyperplane is generically two-to-one over the complexes, with the two points differing by $(N,K)\mapsto(-N,-K)$. What makes the count global is a uniqueness assertion for every escaping sequence, including those for which the prefix, product positions or input differences might diverge. No assertion about ordinary finite critical points being absent is necessary.

## 1. Rulings of the collision hypersurface

We use 43 centered coordinates in increasing degree order, starting at zero. Write $z$ for the CUBIC-LINE parameter, $Y=\Phi(z)$, $J=\Phi'(z)$, and $\mathcal R=J^{-1}$ in zero-based indices. Work first at a general complex $z$ on $\kappa=z_{23}=0$. By the modular tests below $\det J\ne0$. Thus $D$ is an irreducible hypersurface and near its general smooth point a local defining function is inverse $\kappa$. Its gradient is $k=\mathcal R_{23}$ with $k_3\ne0$.

Use $L=X^4+dX^2+eX$, $H=X^8+uX^6+vX^5+b_4X^4+wX^3+b_2X^2+b_1X$, $T=HL$ and $V=\langle 1,X,X^2,X^4,H,T\rangle$. The final output is $FG+E$, with $F,G$ monic of degrees 24 and 20 in $V^2$, and $E\in V$. The top rows, as in PENCIL-44, give
$$
 3d=Y_{42}-4u,\qquad 3e=Y_{41}-4v,\qquad
 w=\tfrac73uv-\tfrac13(Y_{41}u+Y_{42}v)+Y_{39}/4-Y_{42}Y_{41}/6.
$$
The relations hold also on the collision hyperplane.

**Octic uniqueness.** Among lines on $D$ through $Y$ there is exactly one projective direction
$$
 P=mX^8+xX^6+yX^5+jX^3
$$
satisfying the homogenization of the displayed equation for $w$ in $[m:x:y:j]$. In fact $P=H_*=X^8+uX^6+vX^5+wX^3$ is a free readout direction there. The tangent equation forces $j=-(k_8m+k_6x+k_5y)/k_3$. Substitute this in the homogenized equation to obtain
$$
 axy+bxm+cym+fm^2=0,
\quad
 (a,b,c,f)=\left(\tfrac73,-\tfrac{Y_{41}}3+\tfrac{k_6}{k_3},-\tfrac{Y_{42}}3+\tfrac{k_5}{k_3},
 \tfrac{Y_{39}}4-\tfrac{Y_{42}Y_{41}}6+\tfrac{k_8}{k_3}\right).
$$
Since $a(af-bc)\ne0$ this smooth conic is parametrized by
$$
 (m,x,y)=(q(ap+cq),\,p(ap+cq),\,-q(bp+fq)),\quad [p:q]\in \mathbb P^1 .
$$
On it the second and third Taylor coefficients of inverse $\kappa$ along $Y+tP$ are binary forms of degrees four and six. They have the common root $[u:1]$ and no other by §4. This includes all directions at $m=0$.

**Fourth-space uniqueness.** Consider any family of lines $Y+tQ$ on $D$ along which the octic direction above stays fixed. The three rows $k,\mathcal R_2,\mathcal R_3$ annihilate $Q$, by differentiating within this hypersurface. Their evaluation matrix on
$$
 LX^4,\ LX^2,\ LX
$$
is invertible by §4. Since $T$ is itself such a readout direction, no different $T'=(H_*+b'_4X^4+b'_2X^2+b'_1X)L$ is possible, and no nonzero combination of the three displayed vectors is possible either.

**Terminal uniqueness.** Write $\mathcal D=\ker(k,\mathcal R_0,\ldots,\mathcal R_7)$. Thus any direction of a line on $D$ along which all eight prefix coordinates stay fixed lies in $\mathcal D$. At a general point
$$
 \{A\in V^2: A V\subset\mathcal D\}=\langle 1,F,G\rangle.
$$
Indeed one can vary $E,F,G$ independently by $V$ on the hyperplane, giving inclusion. The space $V^2$ has the 17-vector basis of PENCIL-44 because $h=\mathrm{res}(H/L)\ne0$. The linear equations have rank 14 by §4. These statements concern the local inverse at the chosen parameter, without assuming that other preimages agree with it.

## 2. Every escape over a general wall point

Use the ordered two-marking chart of [MARKED-CURVE](MARKED-CURVE.md). Its coordinates can be taken as the prefix, the ordered inputs of two monic products (each of the form $T$ plus a zero-constant vector in $\langle H,X^4,X^2,X\rangle$), and the final scalar and three free old-space lists in PENCIL-44 §4. The degree-20 row of the product difference is nonzero. Write $\ell_1,\ell_2$ for the two positions in $F+\ell G$ modulo $V$ and $Z_i$ for the input differences. Record
$$
H,L,F,G,\ell_1,\ell_2,Z_1,Z_2,(\ell_1-\ell_2)^{-1},\text{ all four ordered input vectors}.               \tag{1}
$$
For $Z_i$ use coordinates on $H,X^4,X^2,X$. Take the closure of the graph of the output and (1) in affine target times the projective completion of the joint affine list (1). Its projective-at-infinity part projects to a closed algebraic subset of dimension at most 42, since the graph is irreducible of dimension at most 43 with nonempty affine part. This set contains every limiting target along which (1) becomes unbounded. In fact it contains $D$, by taking limits from nonzero spacing. Consequently near a general point $Y$ of $D$ any limiting targets so obtained lie on $D$, after excluding the other components. The same holds in a small neighborhood where the tests of §1 on the given local inverse remain valid.

Suppose an arbitrary sequence of such ordered solutions satisfies $Y_n\to Y$ and (1) tends to infinity in norm. We can pass to subsequences throughout. The proof works over $\mathbb C$. Translating the output by *any bounded convergent sequence* of vectors in $V_n$ preserves the escape, since only the old readout changes. Thus the limit vector gives a line on $D$ through $Y$ (take all small scalar multiples).

First take a normalized limiting direction of $H_{*,n}$. It satisfies the homogenized head equation, so §1 forces it to be $H_*$. Since the leading coefficient was one, $u_n,v_n,w_n$ are bounded and converge to the displayed coordinates, and so do $d_n,e_n$. This proof continues to apply at nearby generic points on the translated lines, with the same octic coefficients. If $(b_{4,n},b_{2,n},b_{1,n})$ were unbounded, normalizing $T_n$ by their norm would yield a nonzero combination of $LX^4,LX^2,LX$ giving a line with constant octic direction. This contradicts fourth-space uniqueness. Thus the full prefix converges, and applying that same test to the limit of $T_n$ forces equality of all eight coefficients. This argument too applies to every nearby translated escaping sequence.

Next normalize $G_n-G_n(0)$ by any norm of its coefficient vector. The norm is at least one in the maximum norm. The limiting polynomial $A$ lies in $V^2$ by the constant rank of the 17 basis vectors at the limiting prefix. For any $Q\in V$ choose $Q_n\in V_n$ tending to it. Change $F_n$ by $tQ_n/\|G_n-G_n(0)\|$ and compensate by subtracting $tQ_n G_n(0)/\|G_n-G_n(0)\|$ from the old readout. This preserves the escaping condition (1) because the change to $F_n$ is bounded and the readout is unrecorded. It gives a line in direction $AQ$ on $D$ with the identical limiting prefix. Hence $A\in\langle 1,F,G\rangle$ by terminal uniqueness. Unbounded nonconstant coefficients would give a nonzero $A$ of degree less than 20 with zero constant, impossible. Comparing degrees now gives $G_n-G_n(0)\to G-G(0)$.

The same argument, changing $G_n$ instead, puts every normalized limit of $F_n-F_n(0)$ in $\langle 1,F,G\rangle$. Write $G_n=\bar G_n+c_n$ with $\bar G_n(0)=0$. Since $Y_n-F_nG_n\in V_n$,
$$
 F_n=[Y_n/\bar G_n]_+-c_n[Y_n/\bar G_n^2]_+ ,
$$
where $[\,]_+$ takes the polynomial part at infinity. The omitted terms have negative degree, and the second bracket is monic of degree four. If $c_n$ were unbounded there would be a normalized nonconstant limit of degree four, impossible. Thus both factors are bounded. Their limits have the form $F'=F+\lambda G+\mu,\ G'=G+\nu$ by terminal uniqueness. Subtract $F'G'$ from $FG$ and compare degrees 40, 24, 20 modulo $V$. This gives $\lambda=\nu=\mu=0$.

## 3. Collision and the signed count

In the basis $H,L,X^2,X$ of input differences use the square test of PENCIL-44 §3. Denote its six-component quadratic map by $q$ and its symmetric polarization by $\mu$. At $\kappa=0$, writing $s=\ell+z_{24}$, the right side of the square test equals
$$
 q(2N)+4s\mu(N,K)+s^2 q(R).
$$
Indeed $F+\ell G=M^2-N^2+s(MR-NK)$ modulo $V$. Both necessary quintics $R_i$ vanish to order at least two at zero because the vector agrees with $q(2N+sK)$ to first order. At a general parameter the quintics have full degree five and gcd exactly $s^2$ by §4. The square coordinates $p,\Delta$ of PENCIL-44 are nonzero at this mark. These are tests on the limiting prefix and factors already recovered.

For every sequence from §2 both genuine positions are roots of both quintics, even without the square guards on the sequence. The coefficients converge by $h\ne0$ and the limiting nonzero leading coefficients exclude escape of the positions. Hence both positions tend to $-z_{24}$. Near it one can choose the difference $Z$ analytically up to sign from the six-vector by the formulas of PENCIL-44 ($p,\Delta\ne0$), even defining the same analytic formulas on non-solutions. Choose the sign tending to $2N$ on both positions. Their divided difference tends to $K$, since the formulas reconstruct $2N+sK$ to first order on the limiting six-vector. Explicitly, with $t=(\ell_1-\ell_2)/4$ the polar chart parameters are
$$
 \kappa=t^2,\quad b=-(\ell_1+\ell_2)/2,\quad
 N'=(Z_1+Z_2)/4,\quad K'=(Z_1-Z_2)/(4t).
$$
The two mean inputs, of the form $M'\pm tR'$, are recovered from the $T$-cross vectors of $F+\ell_iG$ by the same affine formulas as in MARKED-CURVE §3. Their means and slopes converge to $M,R$. The remaining old-space coefficients follow by linear reduction. Thus every escaping pair converges in this chart after exchange to the original collision point. This also proves uniqueness of a general complex preimage on the collision hyperplane up to simultaneous negation of $N,K$, by applying the argument to sequences from each such preimage. The exceptional parameters on that hyperplane map to dimension at most 41 and are avoided.

Choose now a general real point obtained from real collision parameters. Such choices exist by the Zariski density of the real hyperplane. The local inverse has a real transverse zero of $\kappa$ on its cubic line since $k_3\ne0$. It contributes one unlabelled solution on the positive side, with constant determinant sign, and no solution on the negative side. The previous paragraphs exclude any other escaping family near the crossing. To justify the global signed comparison explicitly, use the open real ordered two-marking chart with distinct positions. Orient it by pullback of the CUBIC-LINE parameter orientation via the polar coordinates just displayed. This coordinate change is locally invertible for $t\ne0$ by CUBIC-LINE and MARKED-CURVE, and the orientation does not depend on the input swaps or the permutation of positions. A general unlabelled solution is counted eight times in this chart.

All ordered solutions with bounded (1) stay in a compact subset of this chart when $Y_n\to Y$. Indeed the prefix and the ordered inputs are recorded, the difference degree-20 coefficient has bounded reciprocal, and in the representation $F=B_1+zG+F_0$, $G=(B_2-B_1)/\lambda+G_0$ the scalar $z=-\ell_1$ is recorded. The remaining old-space readouts follow by reduction on the monic basis of $V$ and are bounded regardless of whether $h$ tends to zero. The four ordered input vectors in (1) ensure this compactness without any genericity condition on the other inverses. Those input vectors are unchanged in the translations of §2.

For a precise compact comparison, take a small inverse box at the distinguished collision parameter on which $\Phi$ is one-to-one. Shrink the target neighborhood so that preimages cannot meet the boundary of that box, or the boundary of any of its order translates. For small positive spacing, the polar sign choice approaching $2N$ is unique up to the two possible individual input swaps, since $N\ne0$. Equivalently take the union of the translates on the ordered chart. The eight ordered solutions from the local inverse are exactly the solutions inside this union on the positive side. None are there on the negative side. All remaining solutions stay uniformly in a compact subset of the ordered chart for sufficiently nearby targets, by contradiction from the sequence result with the enlarged list. One can therefore compute their degree in an open neighborhood with compact closure, excluding the closed collision boxes and with no solutions on the boundary. The signed sum there is unchanged by the homotopy of nearby targets. This argument does not require the remaining fiber at the wall itself to be finite or regular. Dividing by eight at nearby general targets proves the unit jump. Modulo two the signed sum gives the ordinary parity. Transversality and the open boxes allow the other target coordinates to vary slightly. Generic endpoints can be chosen on the same cubic line by avoiding proper algebraic exceptional sets. Positive dilations preserve the crossing and the counts.

## 4. Finite certificate

Run `python -B collision_walls.py` in this directory. The [coefficient check](collision_walls.py) needs only the standard library. As in [INVERSE-JET](INVERSE-JET.md) use $z=\mathrm{newpoint}(43)$, except set $z_{23}=0$. All tests below are modulo 1009.

* The full coefficient determinant is 435 and $k_3=806$.
* The determinant on the three fourth-space directions is 371. The terminal linear equations have rank 14 and kill $1,F,G$.
* The conic coefficients are $(675,44,64,513)$, with $af-bc=399$. The two forms at $q=1$ in ascending $p$ order are
  $$(582,99,613,926,344),\qquad (473,941,745,284,336,279,777).$$
  Their monic gcd is $p-2$ and both have full degree.
* The values $h,p(0),\Delta(0)$ are $367,169,95$. The two quintics have coefficient lists
  $$(0,0,214,244,995,723),\qquad (0,0,246,8,374,816)$$
  with gcd $s^2$.

For the inverse calculation in direction $P$ take $v_1=\mathcal R P$. Set $v_2$ to minus $\mathcal R$ applied to the quadratic coefficient of $\Phi(z+t v_1)$ and $v_3$ to minus $\mathcal R$ applied to the cubic coefficient of $\Phi(z+t v_1+t^2v_2)$. Then the entries 23 of $v_2,v_3$ are the required forms. The latter interpolation uses 19 points, enough for source degree at most nine in $\Phi$. Every rank lower bound, nonvanishing and coprimality assertion after removal of the known common factors lifts by a nonzero rational minor. This is a classical proof with a finite arithmetic check.

An [independent check](collision_series.py) with python-flint works directly in formal series. It encodes $X^i w^j e^k$ by exponent $i+48j+336k$, where $w$ parametrizes the conic and $e$ is the differentiation parameter. Through order three in $e$ all terms have $i\le44,\ j\le2k\le6$, so no surviving indices overlap. At each successive order the inverse matrix cancels the entire residual in the output coefficients. The checks reproject the actual polynomials modulo the old space to recover both quintics independently of the closed square formula. [Local replay](collision-replay.txt). This verifies the finite algebra of both this proof and [the four real types](SIGNATURE.md).

## 5. No nonzero degree on the compactified real inverse graph

There is a stronger obstruction that does not require using each solution with the same weight in advance. Let $B$ be the real centered coefficient space, dimension 43, with the monomial at the origin. On the ordered two-marking chart choose the ordering $\ell_1>\ell_2$. Take its **real Euclidean** graph closure in $B$ times the projective completion of (1), exactly as in §2 but over the reals. Quotient by the two input swaps. They act linearly on the list and extend to its projective completion. Write $\pi:\mathcal G\to B$ for the result. Let $S$ be the ordinary unit sphere of $B$.

**Theorem.** For every coefficient group $A$ one has
$$
 H_{42}(\pi^{-1}(S);A)=0.
$$
In particular every cycle mapped continuously into $\mathcal G$ with output missing the origin has degree zero about the monomial. This includes families taking values at infinite limits of parameters in this compactification, with arbitrary multiplicities and any further resolution mapping continuously to this graph. It is stronger for this chart than a restriction to bounded or continuous raw weights.

**Proof.** Positive dilation of the monic polynomial acts diagonally on (1), with the degree drop of each coefficient as its weight. The position coordinates have weight four, their reciprocal difference has weight minus four, and the ordered input coefficients have weight 12 minus the degree of their basis element. Thus dilation extends continuously to the projective completion and commutes with the swaps. Every nonzero output normalizes uniquely and continuously to $S$, as in WEIGHTED-LIFTS. The graph over the punctured base is the product of the compact graph $\mathcal G_S=\pi^{-1}(S)$ and a positive scale. The same is true on all dilation-stable pieces.

Consider the finite part with both input differences nonzero. Before quotient and sphere normalization, the domain $\ell_1>\ell_2$ is an affine half-space since the position difference is the difference of the two sums of input coefficients on $H$. Remove the two repeated-input sets, each of codimension four, and the monomial fiber, of codimension at least six because the six independent final readouts are uniquely determined at a fixed target. This leaves a connected smooth 43-manifold. For instance a real semialgebraic subset of codimension at least two in an open convex set can be avoided by a two-segment path with a general intermediate endpoint, by bounding the dimension of the union of rays from either point. The ordered coefficients are recovered continuously on the affine graph as in §3. The finite free quotient and sphere normalization therefore give a connected open 42-manifold $M$ in $\mathcal G_S$. The transverse direction to $S$ comes from the infinitesimal dilation since every output weight is positive. The remaining closed semialgebraic set $Z=\mathcal G_S\setminus M$ has dimension at most 41. Indeed the projective-at-infinity part before normalization has dimension at most 42 by the semialgebraic frontier dimension bound, and the repeated-input sets have still smaller dimension.

There is a free boundary face. Take a general real collision point as in §3, with nonzero output, and normalize it onto $S$. The nonvanishing conditions and the escape conclusion persist under dilation. The position and input data have finite limits along the distinguished inverse from $\kappa>0$, except for the reciprocal position difference, which goes to positive infinity. In the joint projective completion this gives the point supported only on that last reciprocal coordinate. For nearby outputs on $D$ the same conclusion holds. There is no other escaping sequence over the chosen target after quotient, by §§2–3. More precisely, in a small target neighborhood the ordered solutions outside the distinguished inverse boxes lie in a fixed compact subset of the affine chart. Thus near this point at infinity the quotient graph is exactly the graph of the positive-side inverse and its continuous limit on $D$. The output projection identifies it homeomorphically with the closed side $\kappa\ge0$. The face $D\cap S$ is transverse in $S$ because $D$ contains its dilation direction, transverse to $S$, and $D$ is smooth here. Hence at this point $(\mathcal G_S,M)$ is locally the pair of a closed half-space and its interior.

For completeness take a finite semialgebraic triangulation of the compact graph compatible with $Z$. There are no 42-simplices in $Z$. In a top cycle the coefficients on the 42-simplices of the connected manifold part agree up to orientation along neighboring facets, since every interior facet there has precisely two incident top simplices. Any two such simplex interiors are joined through neighboring facets by a path in $M$ avoiding the codimension-two skeleton. At a general facet of the free boundary face there is precisely one incident top simplex, whose coefficient must therefore vanish. The entire cycle vanishes, proving the assertion for any coefficients. Equivalently one may restrict a top homology class to local homology on $M$ and use the half-space chart to force the locally constant multiplicity to vanish. The semialgebraic finite quotient used here can be realized in Euclidean coordinates, for example by sending a projective point to its orthogonal rank-one projector and taking the coefficients of the product of the affine linear forms $1+\langle gP,t\rangle$ over the finite swap group on these projectors. Factorization separates orbits, and compactness gives a homeomorphism onto the image on the sphere.

Normalizing by positive dilation is homotopic on the punctured output space to ordinary radial normalization (the two normalizations move each coordinate by a positive factor). Thus any continuous map into this graph on a sphere about the monomial, with nonzero output, gives output degree zero. In particular the uniform coefficient error for such a family cannot be strictly less than the sphere radius, as the straight-line homotopy would otherwise give degree one. The constant monomial is a graph value, for example by shrinking a nonzero output and taking a convergent graph subsequence over the compact target ball. This makes the minimax radius sharp, including when families are allowed to hit the monomial.

One can likewise exclude every local Brouwer-degree certificate from a map factoring continuously through $\mathcal G$ near the monomial on its full bounded parameter domain. Any nonzero degree would persist on a small target ball. Restrict to the preimage of that open ball, where the map is proper by the boundary condition. Over this ball the connected interior and free face argument gives zero top locally finite homology of the graph, in dimension 43. To see connectivity, shrink any compact path in the ordered punctured chart by a common positive dilation and connect its endpoints by dilation rays inside the ball. The free face can also be shrunk into that ball. Proper pushforward of the locally finite fundamental class through this graph therefore has degree zero. Alternatively for a bounded open domain with continuous map on its closure and boundary avoiding the monomial, exhaust the compact zero set by a finite union of small closed grid cubes in the domain with the zero set in their interior. The resulting boundary cycle maps into the punctured graph and its degree vanishes by the spherical assertion alone.

This is a restriction on topological methods with a continuous lift to the stated graph. It gives no implication from zero to non-surjectivity and does not rule out changing between unrelated inverse data discontinuously or using a quotient in which those data have been identified.

# The actual degree-drop flag and an obstruction to contracting it

Let $(m,n)=(6,32),(7,44),(8,56)$ and take one ordinary history,
respectively [A, B, C, the seven-product history, or history
39](SYNTHESIS.md). Histories include the operand degrees. In
particular, A uses $(12,4,16)$ then $(16,16,32)$, B uses
$(12,8,20)$ then $(20,12,32)$ and C uses $(12,12,24)$ then
$(24,8,32)$ after the common prefix.
We retain the full ordinary coefficient space, including free
readouts. Write
$$
         k=m+2,\quad d=n+1-k,\quad E=\Pi_n,\quad E_0=\Pi_{n-1}.
$$
Let $\Omega$ be the Grassmannian closure of the **actual final
$k$-spaces** of this history. Let $\Omega_0$ consist of its members
contained in $E_0$. These are compact semialgebraic sets. The proof
below does not substitute the generally larger collection of all
$k$-spaces contained in the closed image.

The first assertion is positive. In every one of the five histories
the whole projective family
$$
 \mathcal S=\{\,\Pi_m+\langle P\rangle:
                   P\in E_0\setminus\Pi_m\,\}
       \simeq \mathbb {RP}^{d-1}                                  \tag{1}
$$
is contained in $\Omega_0$, with the full preceding flag converging
to consecutive powers. At degree at most $n-2$ there is a second
set of flag limits over exactly the same final spaces, realizing
every quartic direction.

A contraction, even just a homological filling in a frame bundle
as in §2, would imply all-target coverage in closure. However
the contraction cannot retain a continuous second gate. More
substantially, in history **A** §§3–5 exclude this contraction
even in $\Omega$ with every intermediate space forgotten. This
is an obstruction to a method. It does not prove a missing real
target.

## 1. Taylor limits in the actual flags

Set $c=1$ at 32 and $c=3/2$ at 44 and 56. Use the regular
uncentered inverses at $X^n+cX^{n-1}$ of [J16](../degree32/function-field-abc/J16/README.md) and [BOUNDARY-AXES](BOUNDARY-AXES.md).
The extra interval verification in [drop_flag.py](drop_flag.py)
checks that each of their spaces $W_i$ after $i=1,\ldots,m-1$
products projects isomorphically onto the rows $0,\ldots,i+1$.
For every $P$ of degree $n-1$ with leading coefficient $c$, take
$$
                     Y_t=X^n+t^{n-1}P(X/t).
$$
This tends to the specified center for either sign of $t$.
Use its regular inverse branch and substitute $tX$ in the programs.
A basis of each old space before substitution can be chosen
analytically with rows through $i+1$ the identity. Divide the vector
starting at $X^j$ after substitution by $t^j$. The upper coefficients
are $O(|t|)$ and the vector converges to $X^j$. Thus simultaneously
$$
              W_i(tX)\to\Pi_{i+1}\quad(i<m),\qquad
              W_m(tX)\to\Pi_m+\langle P\rangle ,
$$
where the last assertion uses the actual output $P+tX^n$.
These spaces vary analytically through $t=0$ in the displayed
charts. Since scalar multiples give the same extra line,
and the top-degree points used are dense in (1), this proves
the assertion on all of $\mathcal S$.

For the second assertion let $P$ have degree $n-2$ and leading
coefficient $a\ne0$. Prescribe a finite real $b$ and consider
$$
        P+\tau\big(X^n+(nb/4)X^{n-1}\big),\qquad \tau\to0 .
$$
Center by substituting $X-b/4$. Divide by $\tau$ and scale the
input by $L=\sqrt{|a/\tau|}$ with the monic adjustment $L^{-n}$.
This tends to $X^n+\operatorname{sgn}(a/\tau) X^{n-2}$.
Use the corresponding [ALL-LINES](ALL-LINES.md) inverse. At either center the
projection property above is verified for every $3\le i<m$.
Undoing the input dilation and then the fixed translation gives
the limits $\Pi_{i+1}$ for those $i$ and (1) for the last space.
The second space is exactly $\Pi_2+\langle X^4+bX^3\rangle$
in the original variable. Take closures in $b$ and $P$. All
quartic directions, including the cubic limit, are possible at
every point of (1) with $\deg P\le n-2$.

The checker uses 320-bit Arb for the five degree-drop and ten
axis centers. Five midpoint proposals are followed by a test
on radius $r=2^{-100}$ in the original centered chart. The
center correction is below $r/4$ and the preconditioned derivative
defect is below $1/4$ on the box. This proves the regular inverse
by contraction, including the ordinary input translation when
required. The low Taylor determinants on the same boxes all have
absolute value above $2^{-32}$ in the indicated ranges. To compute
the uncentered Taylor entries the checker evaluates centered
registers at $X+c/n$. It uses the actual two products
$A+2\sqrt\kappa B,A-2\sqrt\kappa B$ in that order.
In A the penultimate pivot may be represented by the mean $M$.
In B the constant in the lower correction of the fifth product
only shifts that product by a multiple of the octic. The
[replay](drop-flag-replay.txt) reports all determinant checks.

## 2. What a contraction would give

Use the ordered orthonormal frame bundle $\widehat\Omega$ of
the tautological $k$-plane. The sphere $S^{d-1}$ of unit vectors
$P$ in $E_0\ominus\Pi_m$ has a map
$$
      s(P)=(1,X,\ldots,X^m,P)\in\widehat\Omega .
$$
If this sphere is zero in $H_{d-1}(\widehat\Omega;\mathbb F_2)$,
the closed image of the history is all of $E$.

Indeed if an exact-degree $p$ were missing, it would be in none
of the limiting spaces by the Grassmannian representation in
[WORST-ERROR](WORST-ERROR.md). Project along $p$ to $E_0$ and apply Gram–Schmidt
to the frames. This gives a map to the real Stiefel manifold
$V_k(\mathbb R^n)$ which is unchanged on $s$. There $s$ is
a last-vector sphere fiber. To see that it is nonzero in mod-two
homology, observe that over $V_{k-1}(\mathbb R^n)$ the orthogonal complement
of the first $k-1$ vectors is a stably trivial rank-$d$ bundle.
Its top Stiefel–Whitney class vanishes. The [sphere-bundle Gysin
sequence](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/milnor-stasheff2.pdf#page=151) therefore gives a degree-$(d-1)$ class restricting to
the generator on the fiber.

In particular nullhomotopy of the unframed double cover onto
(1) would suffice. For a direct proof, such a filling would
extend the tautological plane along (1) to $\mathbb{RP}^d$,
by attaching the top cell along its standard double cover.
The total Stiefel–Whitney class of this extension is $1+x$,
since its rank $k$ is strictly below $d$ and restriction to
the hyperplane is an isomorphism in degrees below $d$.
Here $x$ is the degree-one generator. Projecting along an
omitted $p$ to $E_0$ would give a complement of rank $d-1$
with total class $(1+x)^{-1}$, impossible at $x^d$.

A caveat concerns retaining the intermediate flags. Write
$(q_4,q_3)$ for a unit direction of the second gate modulo
$\Pi_2$ in the two coordinates of degrees four and three.
The highest two entries of every element of the last space
are proportional to
$$
                              (q_4,nq_3/4).
$$
This follows by leading coefficients at each step, including
the cancellation of the two copies of 24, and it persists in
flag limits. Suppose a disk filling the unframed sphere retained
a continuous second line. On the disk lift this line to a unit
direction. It must be constant on the boundary, since the points
of degree $n-1$ are dense there. Choose its sign to be $(0,1)$
on the boundary. Rotate the top two entries continuously, using
the unique orientation-preserving rotation sending the normalized
displayed direction to $(0,1)$. It is the identity on the boundary.
This gives a filling inside $\operatorname{Gr}_k(E_0)$ itself,
contradicting the same Stiefel–Whitney calculation. This is
why the ambiguity in the actual flag limits in §1 matters.

## 3. A terminal quotient for A

In A, $n=32$, $k=8$, $d=25$. We show that even the space
$\Omega$ with all the earlier choices forgotten admits a
continuous map to $\operatorname{Gr}_8(\Pi_{31})$ equal to the
identity on $\Omega_0$. Consequently neither test in §2 can
work in this particular $\Omega$.

Write $Q=X^4,S=X^2$, and work in the centered variable. The
centering parameter is retained separately as one real coordinate.
Use the first four products of [J14](../degree32/function-field-abc/J14/README.md).
$$
\begin{aligned}
 H&=X^8+hX^6+B X^5+\chi X^3,\\
 T&=X^{12}+d_0X^{10}+fX^9+gX^7+t_6X^6+t_5X^5+t_3X^3,\\
 g&=\chi+h(f-B)+B(d_0-h),\\
 V&=\langle1,X,S,Q,H,T\rangle,\qquad V_+=V\cap X\mathbb R[X].
\end{aligned}
$$
The fifth product gives $U=V+\langle M\rangle$ where, modulo $V$,
$$
        M=(T+\omega H+P)e,\qquad
        P\in\langle Q,S,X\rangle,\qquad e=Q+aS+bX .
$$
Only this section uses $d_0$ for a coefficient. In the twelve
write $\delta=d_0-h$, $\epsilon=f-B$, and $L=Q+\delta S+\epsilon X$.
Use the following open conditions on $U$.
$$
  \chi-hB/2\ne0,\qquad h+a-d_0\ne0,\qquad
  D(\delta,\epsilon)D(a,b)\ne0,\quad
  D(r,s)=\chi-hs-Br+2rs.                                        \tag{2}
$$
All such parameters are real choices by the triangular readback
in J14 §2.

There are exactly 15 free parameters of $U$ here. These are the
eight entries of $H,T$, the six parameters $a,b,\omega,P$ and
the centering. They are recovered from $U$ by the pivot filtration.
The quartic determines the centering. The octic and twelve are
reduced modulo the earlier pivots. In $M$ modulo $V$, rows 14
and 13 determine $a,b$. After subtracting $Te$, row 10 after
removal of row 12 by $T$ has multiplier $h+a-d_0$ on $\omega$.
Now $P$ is recovered because multiplication by $e$ modulo $V$
on $\langle Q,S,X\rangle$ is injective under $D(a,b)\ne0$.

The last products of degree 32, normalized and taken modulo $U$,
give precisely
$$
               Y=M^2+2Mu+u^2-N^2\bmod U,\qquad u,N\in V_+ .       \tag{3}
$$
This follows by taking the mean and the half-difference of the
two lower shifts. Constants in either disappear modulo $U$.
The terminal space $U+\langle Y\rangle$ recovers $U$ as its
intersection with $\Pi_{16}$ throughout this chart. It also
recovers $Y\bmod U$ by leading normalization. Thus (3) concerns
the last space itself.

Here are some useful linear tests. The space $V^2$ has, in
addition to $V$, the following eleven basis classes.
$$
 T^2,\ TH,\ TQ,\ TS,\ TX,\ H^2,\ HS,\ HX,\ QS,\ QX,\ X^3 .        \tag{4}
$$
Indeed the potential ambiguity between $TQ$ and $H^2$ is settled
by row 11, where
$TQ-H^2-(d_0-2h)TS-(f-2B)TX$ has coefficient
$-D(\delta,\epsilon)$. All other leading degrees then separate.
The products $HQ$ and $Q^2$ reduce using $HL\bmod V$ in the
span of $QS,QX,X^3$ and the identity for $H$.
In passing to $V^2/U$, eliminate $TQ$ by $M$.

Multiplication $u\mapsto Mu\bmod V^2$ on $V_+$ is injective.
Row 28 first detects the $T$ component. Subtracting a multiple
of $T^2$ from $MH$ gives row 22 equal to $h+a-d_0$. The
remaining three columns are independent because
$$
        MQ-TH-(a-h)MS-(b-B)MX
$$
has row 15 equal to $-D(a,b)$ and rows 18 and 17 zero.
Elements of $V^2$ of degree at most 19 have zero row 15.
This recovers $u$ from (3), locally with uniform bounds.
All further choices are exactly the square map
$N\mapsto N^2\bmod U$ in five variables, with the sign of $N$
forgotten.

## 4. The open part and a genuine one-sided boundary

Write $N=qT+jH+kQ+lS+m_1X$. The square map is injective up to sign
and immersive off a set of codimension at least two in this
five-space, including against competitors from the exceptional set,
as follows.

For $q\ne0$, coefficients on $T^2,TH$ in (4) give $q^2,2qj$.
After fixing the sign of $q$, any competitor has the form
$N'=N+\lambda e$ by the $TS,TX$ equations. If $\lambda\ne0$,
then
$$
             e\,\big((N+N')/2-q(T+\omega H+P)\big)\in V .
$$
Here the term in parentheses is $(j-q\omega)H$ plus a member
of $\langle Q,S,X\rangle$. The row-10 test after removing $T$
forces $j=q\omega$. The multiplication test for $e$ then gives
$kQ+lS+m_1X-qP\in\langle e\rangle$. This is codimension three
together with the condition on $j$. The same tests apply to
a kernel of the differential by using $N$ as the midpoint.

For $q=0,j\ne0$, use $N=jH+kL+l'S+m'X$.
The first three of the last six entries of (4) recover
$j^2,2jl',2jm'$. The last three have the form
$$
        k^2 A+2k\big(j B_0+l'(1,0,\epsilon)+m'(0,1,\delta)\big)
                        +(0,0,2l'm'),
$$
where $A$ is the residual of $L^2$ and $B_0$ that of $HL$.
In particular $A=(2\delta-h,2\epsilon-B,2\delta\epsilon-\chi)$
is nonzero by (2). Generically the first two vector coefficients
are independent since the two displayed vectors multiplying
$l',m'$ are. Hence $k$ is recovered uniquely with injective
differential, and the transverse variation of $q$ is detected
by $TH$. We removed only a proper subset of $q=0$. We may
also discard all $q=j=0$.

All possible escapes of the square input with bounded output
in this quotient are controlled at every base satisfying (2),
including moving bases converging to such a point.
A limiting projective direction must square into $U$.
Thus $q=0$ by degree, then $j=0$ by the $H^2$ coordinate.
If $k\ne0$ the remaining three equations give
$2l=hk,2m_1=B k,2lm_1=\chi k^2$, contrary to (2).
So the direction is either $X$ or $S$.

For $D=X$ or $S$, the multiplication map by $D$ on the
four-dimensional complementary coordinate subspace of $V_+$
is injective modulo $U$. Its leading degrees are $13,9,5,3$
or $14,10,6,3$, respectively. Write $N=cD+R$ with
$R=o(|c|)$ in that complement. Since $D^2\in V$, boundedness
of $2cDR+R^2\bmod U$ and the uniform positive lower bound of
this injective multiplication imply $R=O(1/|c|)$. The limiting
square therefore belongs to the four-space of products $2DK$.
Both such spaces have zero $T^2$ and $H^2$ coordinates in (4)
after elimination of $TQ$. They meet no finite image with
$q\ne0$ or $j\ne0$.

Now use the $X$ end and choose $K_T\ne0$ on the complement
of $X$. With the sign of $N$ forgotten, the formula is
$$
        N=X/\sqrt\tau+\sqrt\tau K,\qquad
        N^2\equiv 2XK+\tau K^2\pmod U,\qquad \tau>0 .              \tag{5}
$$
At $\tau=0$ the coefficient of $TX$ is nonzero, so there is
no competing $S$ end or finite square. The four $K$ columns
are independent and the $\tau$ derivative has $T^2$ entry
$K_T^2\ne0$. The map is therefore an embedding in a neighborhood
of this point even on extending to both signs. Every sequence
of true squares tending to this point must be in this chart
with $\tau\to0$ and $K$ tending to the given value, by the
escape classification and the injective multiplication test.

These calculations give a genuine local half-space of $\Omega$
with its edge **outside** $\Omega_0$. Indeed near the chosen
limit the last space still has degree 32, and $U$ and $Y\bmod U$
are recovered continuously. The pivots and (2) remain valid.
The linear recovery of $u$ is bounded. The only square parameters
which can occur are the ones just proved, and all $\tau>0$
are true choices. This identifies the closure on this neighborhood
with the closed half of (5).

## 5. Why that boundary rules out the filling

The generic finite locus described in §§3–4 is a smooth
25-dimensional manifold open in $\Omega\setminus\Omega_0$.
The coordinate inverses are local and unique on the sign quotient,
and §4 excludes competing unbounded branches there. Its complement
in $\Omega$ has dimension at most 24. To see this, the original
parameterization uses at most $15+5+5=25$ variables for the true
spaces. Even a failure of one of (2) costs a dimension. The normalized
$H,T$ still satisfy the same formulas, and $M$ modulo $V$ still
comes from $(T+\omega H+P)e$, by the operand degrees. The excluded
square data have codimension at least two at general base.
Semialgebraic closure adds only lower-dimensional strata.

Every point of this manifold can be joined in it, at its fixed
$U,u$, to points tending to a half-space edge from (5). Indeed
the removed set in $\mathbb R^5$ has codimension at least two,
so its complement is path connected. For small $\tau>0$ choose
$K_T\ne0$ and general remaining $K$ to avoid the removed set.
Passing to the sign quotient preserves this connection.

It follows that the top relative homology in degree 25 of
$(\Omega,\Omega_0)$ is zero over any field, including any
rank-one local system. Triangulate the compact semialgebraic pair
compatibly with the lower-dimensional exceptional strata. On each
open smooth component the local coefficients of a top relative
cycle propagate by the adjacent simplex relations, with possible
sign changes. They must vanish at the interior of an ordinary
half-space edge outside $\Omega_0$, where only one simplex is
incident transversely after local subdivision. Hence they vanish
on every component. There are no top simplices left in the
exceptional set.

Let $Q_*$ be the rank-25 orthogonal complement of the tautological
8-plane in $\Pi_{32}$. In particular
$$
                 H^{25}(\Omega,\Omega_0;\mathbb Z_{\det Q_*})=0 .
$$
For example, take the finite relative integral cellular cochains
twisted by this orientation system. Over every prime field the
top cohomology vanishes by duality of the chain and cochain
complexes with dual coefficients. Reduction of the integral
top cokernel modulo every prime is then zero, which forces
this finitely generated group to vanish.

Over $\Omega_0$ choose the unit section $X^{32}$ in $Q_*$.
The obstruction to extending this section lies in the displayed
group, because the fiber sphere is 23-connected and the base
has dimension 25. There is no higher obstruction. Let $p(V)$
denote the resulting continuous unit section on $\Omega$.
It cannot be $-X^{32}$ since that would put $V$ in $\Omega_0$,
where its value is prescribed with the other sign.
The shortest rotation taking $p(V)$ to $X^{32}$ in their plane
is therefore continuous, with the identity at equality.
It maps $V$ into $\Pi_{31}$ and acts identically on $\Omega_0$.
Applying the same rotation to frames gives the claimed obstruction
to contracting or bounding the sphere from §2.

This continuous family of avoided vectors depends on the space.
It need not give a **single** vector avoided by all spaces.
The real density question is consequently still open here.

## 6. What changes in the union of the actual histories

Here all three histories are allowed at degree 32. Write
$X_*=\Omega_A\cup\Omega_B\cup\Omega_C$, $D_*=X_*\cap
\operatorname{Gr}_8(\Pi_{31})$ and
$Z_*=\Omega_B\cup\Omega_C\cup D_*$. The following argument
concerns equality of **final spaces** in a compactified family.
Distinct final spaces may still read out the very same target.

**Separation by the product quotient.** An A space of degree
32 with old space $U$ as in §3 satisfying (2) cannot be in
$\Omega_B\cup\Omega_C$. This holds also at the half-space
edges in §4. In fact a converging sequence from B or C would
give
$$
    V_i=W_i\cap\Pi_{12}\longrightarrow V,\qquad
    U_i=W_i\cap\Pi_{24}\longrightarrow U ,
$$
where $W_i$ are the approaching true final spaces. The dimensions
are unchanged at the limit, so intersection is continuous. In
particular the square spaces $V_i^2$ converge to $V^2$. For
clarity, the upper bound 17 follows for every nearby prefix by
the same reductions as in (4), after centering by its quartic.
The 17 independent columns at the limit remain independent.

Choose $M_i'\in U_i$ with $M_i'\to M$ of degree 16 in the limit,
and $Y_i\in W_i$ monic of degree 32 tending to a monic vector in
the limit space. Put $a=20$ in B or $24$ in C and
$D_i=[X^a]M_i'$. Eventually $D_i\ne0$, since otherwise a subsequence
of $M_i'$ lies in $V_i$, but $M\notin V$. Also $D_i\to0$.
The fifth product belongs to $V_i^2$. The last product is its
monic normalization plus a vector of $V_i$, times a monic
$L_i\in V_i$ of degree $32-a$. A constant in $L_i$ can be moved
to the old readout. Consequently
$$
             D_iY_i=M_i' L_i\bmod V_i^2,\qquad L_i(0)=0.           \tag{6}
$$
By the injectivity in §3, multiplication by $M_i'$ modulo $V_i^2$
on $V_i\cap X\mathbb R[X]$ has least singular value bounded
away from zero. This follows also by taking convergent unit vectors
and passing to the quotient via orthogonal projection. Therefore
(6) forces $L_i\to0$, contrary to its monic coefficient. The
proof permits both operands and all cancellation coefficients
before normalization to be unbounded.

This argument is reusable whenever the prefix dimensions, the
dimension of its product space and the lower partner space are
stable. If the normalized higher pivot collapses, a limit
multiplication cannot be injective on the limiting partner
space modulo the prefix products. The fixed constant convention
removes the trivial kernel of multiplication by an old factor.
The proof of this necessary condition is exactly (6).

**Consequence for the joint topological test.** Any section of
the unit sphere of the orthogonal complement bundle on $Z_*$
extends to $X_*$. In particular the existence of a continuous
unit perpendicular vector agreeing with $X^{32}$ on $D_*$ is
unchanged by adjoining A to B and C.

Indeed the open smooth locus of §5 and its chosen half-space
edges are disjoint from $\Omega_B\cup\Omega_C$ by (6). They
retain their neighborhoods there in the union, since the other
two families are closed. The rest of $X_*\setminus Z_*$ outside
that smooth locus has dimension at most 24. Apply the relative
cycle argument of §5 to $(X_*,Z_*)$. Every top simplex off $Z_*$
propagates to a one-sided edge off $Z_*$, so the top relative
group still vanishes over every field with the required local
coefficients. The integral cokernel argument gives
$H^{25}(X_*,Z_*;\mathbb Z_{\det Q_*})=0$. The relative section
extension follows by the same cell argument. Equivalently,
after extending over the relative 24-skeleton the integer
degrees on 25-cell boundaries give the twisted cocycle. Changing
the extension on the 24-cells realizes any change by a coboundary,
so all these degrees can be made zero.

This removes A **only for this section obstruction**. It leaves
open a potential joint coverage advantage of A through different
spaces meeting the same targets, and the regular exterior
[separation of prefixes](MIXED-SEPARATION.md) is compatible
with that possibility.

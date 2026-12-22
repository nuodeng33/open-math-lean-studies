# Forgetting every intermediate space at degree 32

Use [DROP-FLAG](DROP-FLAG.md) §§1–5 and [DROP-B](DROP-B.md) §§1–4. Let
$\Omega=\Omega_A\cup\Omega_B\cup\Omega_C$ be the compact union of
the three actual final 8-plane families, with every intermediate
choice forgotten. Write $D=\{W\in\Omega:W\subset\Pi_{31}\}$.
The conclusion of DROP-B holds unchanged for the **union**. In
particular a filling of the degree-drop sphere by the last spaces
of the three dominant histories would imply that the ordinary
complex degree of B is odd. No parity evaluation is assumed.
This statement concerns the indicated compactification of spaces,
not arbitrary subspaces of the closed output set.

## 1. Exclusion by the last multiplication

Write $V$ for the common fourth space and $U$ for the fifth.
At a space of ordinary pivots they are recovered from the last
space by intersection with $\Pi_{12}$ and $\Pi_{24}$, respectively.
These two intersections have dimensions six and seven in each
of the ordinary pivot patterns, so converge under any convergence
of these spaces to one of the three patterns.

Suppose a sequence with higher fifth pivot $z$ tends to a space
of lower fifth pivot $z'$. Choose $M'_i\in U_i$ tending to the
distinguished monic fifth vector $M$ there, with
$c_i=[M'_i]_z\ne0$. Thus $c_i\to0$. Choose bounded monic vectors
$Y_i$ of degree 32 in the converging last spaces. For the sequence
one may use true programs by taking a diagonal sequence. The last
product has factors $M'_i/c_i+u_i$ and $L_i$, with $u_i\in V_i$
and with $L_i$ monic of degree $32-z$ and zero constant.
Any change of the constant is absorbed in the old readout.
Consequently
$$
                         c_iY_i-M'_i L_i\in V_i^2 .                   \tag{1}
$$
Indeed $U_i\subset V_i^2$ and $u_i L_i\in V_i^2$.
Divide by $\|L_i\|\ge1$, and take a subsequential limit of the
unit vectors $L_i/\|L_i\|$. In the original coordinates the
constant was chosen zero, or one may make that choice in
converging centered coordinates throughout.

At the generic A bases and the A half-space edge of DROP-FLAG,
$V^2$ has dimension 17, so $V_i^2\to V^2$ after passage to
the full-rank neighborhood. By DROP-FLAG §3 multiplication by
$M$ on $V^+$ modulo $V^2$ is injective, contradicting (1).
Thus neither B nor C supplies any such A space. This includes
the entire path in a generic terminal fiber to the A half-space
edge.

For a B space a C approach has $L_i\in V_{8,i}^+$. At $D_0\ne0$
the same argument uses the injectivity of $M V_8^+$ modulo $V^2$
from DROP-B §§2–3, including on the orientation-reversing
B seam. At $D_0=0$ the space $V^2$ may drop dimension. Use
the continuous upper-row test from DROP-B §2 instead. For a vector
of degree at most 28, remove row 24 by $T^2$ and row 20 by $TH$
in descending order. Test the residual rows $28,22,21,18,17,15$.
These rows annihilate every $V_i^2$, regardless of the dimension.
Applied to $Mw$ with $w\in V_8^+$, they detect the $H$ entry by
row 28 and reduce the rest to a multiple of $L_0$ by rows 22 and 21.
The last three rows on $M L_0$ give a triangular transform of
the residual $K$ from DROP-B (2), which is nonzero on the chosen
finite smooth locus. Thus (1) is again impossible. This retains
the crossing of the fourth-gate divisor used in that proof.

Approach from a lower fifth pivot to a higher one is impossible,
since the limiting old space is still contained in the smaller
degree bound. This proves all the exclusions needed at the
specified strata.

## 2. The C edge

Use a generic base $V$ with the two conditions
$D_0\ne0,\ \chi\ne hB/2$ in the notation of DROP-B.
The centered representatives can be taken as
$$
       P=(T+M)^2-N^2,\quad M,N\in V_8^+,\qquad
       Z=(P+u)(H+w),\quad u\in V^+,\quad w\in E_+ .
$$
Here $E_+=\langle Q,S,X\rangle$. Only the classes of $P$ modulo
$V$ and of $Z$ modulo $U=V+\langle P\rangle$ are recorded.
There are $9+8+8=25$ parameters including centering.
The four coefficients of $M$ are recovered linearly from
$TH,TQ,TS,TX$ in DROP-B (3). The remaining square map is
$N\mapsto N^2\bmod V$, with $N$ considered up to sign.

Write $N=jH+kL_0+lS+m_1X$. We may restrict to $j>0$ by the
sign quotient. The $H^2,HS,HX$ entries give $j^2,2jl,2jm_1$.
In the last three entries the vector has the form
$$
             k^2 A+2k(jB_0+lC_1+m_1 C_2)+(0,0,2lm_1),
$$
where
$$
     A=J_{L_0}L_0,\quad C_1=J_{L_0}S,\quad C_2=J_{L_0}X,\qquad
                       B_0=\pi(HL_0-T).
$$
The first three vectors $A,C_1,C_2$ form a basis since $D_0\ne0$.
Failure of independence of the coefficients of $k^2,k$ therefore
imposes two conditions on $l,m_1$. Off this set the square is
uniquely and immersively recovered. For fixed $j>0$ this
removal preserves path connectedness, and the total retained
positive half is path connected.

The only unbounded square directions at this base are $S$ and
$X$, by the same calculation as DROP-FLAG §4 without $T$ in
the square input. Multiplication by either one is injective
on its three-dimensional coordinate complement modulo $V$.
The transverse terms are again $O(1/|c|)$ when the leading
coefficient in the escaping direction is $c$. Take
$$
               N=X/\sqrt\tau+\sqrt\tau\,K,\quad
               K\in\langle H,Q,S\rangle,\quad K_H>0 .
$$
The reduced square is $2XK+\tau K^2$. Its boundary value
has nonzero $HX$ entry and zero $H^2$ entry, excluding any
finite input and the $S$ end. Its three $K$ columns are
independent and the transverse derivative has $H^2$ entry
$K_H^2\ne0$. Every true sequence tending to the boundary
is therefore in this same half-chart. The retained positive
half of the finite square locus reaches it: at small $\tau>0$,
the coefficient of $k$ in the displayed test points to $C_2$
up to scalar in the limit, independently of $A$.

The last two shifts are uniformly recovered at these finite
and limiting points. In $Z-PH$, the entries of $Pw$ at
$28,26,25$ detect $w$ triangularly, since all other terms
under consideration have degree at most 24. A kernel of
$u\mapsto u(H+w)\bmod U$ would have to lie in $V_8^+$ by
degree 20. The product then has degree below 24, so reduction
is modulo $V$. The only possible failure is
$\pi((H+w)L_0-T)=0$ by DROP-B §2; it costs three coordinates
since $J_{L_0}$ is invertible. Exclude this locus. In the
boundary chart remove the divergent $X^2/\tau$ from the old
product by using its bounded representative, translating $u$
accordingly.

Thus C, like A, has an ordinary half-space edge outside $D$
accessible from each component of the retained finite smooth
part. The excluded parameters and the added frontier have
dimension at most 24. The edge also remains a half-space
of the full union by §1.

## 3. Consequence for the union

Take top cochains relative to $D$ with the orientation system
of the rank-25 complement. The incidence of adjacent top
simplices along regular faces propagates their generators,
possibly changing sign. In each A and C component the generator
is killed by a half-space edge. In B the smooth open subset
is connected and contains the reversing loop after adjoining
its seam, so its generator has order at most two. All these
relations persist in the union by §1. Lower-dimensional
identifications can impose extra relations but cannot create
additional generators. Thus the relative Euler obstruction
from a general constant $p$ with positive leading coefficient
is just the parity of the real B inverse count times the one
possible generator. Generic real and complex counts have the
same parity as in DROP-B. If the parity is even the same
continuous rotation argument gives the map to
$\operatorname{Gr}_8(\Pi_{31})$, relative to $D$. This proves
the stated consequence.

## 4. Audit and scope

The finite recovery, the bounds across $D_0=0$ and the last
multiplication test have been checked separately against the
normalized products. In particular the determinant in the
three low rows is $-D_0$, the cubic term in the recovery on that
divisor is $-\pi(K_0^2)$, and the coordinate change
$(\tau,v)\mapsto(1/\tau,\tau v)$ has determinant $-\tau$.
The rank of $V^2$ need not persist on the divisor. This is why
the separate six high rows in §1 are essential.

These are classical arguments about a particular compactification.
They use the semialgebraic triangulation and sphere-bundle obstruction
arguments of [DROP-FLAG](DROP-FLAG.md). The conclusion when $D_B$
is even is the existence of a **space-dependent** perpendicular
section. A real hole would supply a **constant** missed target.
The first conclusion does not supply the second. Conversely,
an odd degree of B alone would suffice for $d(6)=32$ independently
of the sphere test. Neither direction here uses local convexity.

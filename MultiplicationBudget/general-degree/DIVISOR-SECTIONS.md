# Direct second coefficient and universal rational shifts

This gives actual regular programs on growing sets of remainders
for [the universal divisor](UNIVERSAL-DIVISOR.md). Use the same
three certified boxes as in [the first-order checks](DIVISOR-AUDIT.md).
Run `python -B multiplier_second.py` with
[rational_multiplier.py](rational_multiplier.py) beside
[the script](multiplier_second.py). Both use only the standard
library. See [the replay](universal-replay.txt). The scale convention
in this note uses large $s$, the reciprocal of the small parameter
in the closure theorem.

## 1. Statement

There exist fixed rational shifts $t_*,u_*,v_*$ and $\epsilon>0$,
all independent of the input, for the single rational divisor $D$
of the uniform divisor theorem. Take the coefficient supremum norm.
For any real degree-32 input $P$ with leading coefficient $a\ne0$,
for every sufficiently large real $s>0$, the two polynomials
$$
 Q(X)=D(X)P(s(X+t_*))+R_1(X),\qquad
 N(X)=D(X)Q(X+u_*)+R_2(X)
$$
simultaneously have genuine **regular** real evaluations at seven
and eight products, respectively, for **all** ordinary remainders
with
$$
       \|R_1\|+\|R_2\|\le\epsilon |a|s^{32}.
$$
The scaled and translated lower quotient has exactly the minimum
cost of $P$. For a degree-44 input $Q$ with leading coefficient $a$,
the analogous assertion at eight products holds for
$D(X)Q(s(X+v_*))+R$ with $\|R\|\le\epsilon |a|s^{44}$.
The shifts belong to nonempty open sets, which is why rational choices
are possible. The proof gives algebraic descriptions and dyadic
enclosures of the contact centers, without requiring the eventual
rational shifts to equal the contact values.

These growth bounds can use all of $\Pi_{43},\Pi_{55}$ in place
of the ordinary remainder spaces if preserving the quotient is dropped.
All estimates are uniform on compact sets of lower inputs of the specified
degree. The all-unbounded-remainders **closure** result remains separate.
It uses the exact contact shifts depending on the normalized lower input,
as in the uniform divisor theorem.

## 2. Full second coefficient tested directly

Use the notation of [DOUBLE-CROSSING](DOUBLE-CROSSING.md) §§1–6,10. Write $4\Lambda=N_{17}$,
and $c=[h^2]\Theta$ on the chosen branch with the quartic and cubic
parameters set to zero. The scalar to test is $J=\Lambda-c$.
In (6) include the full centered $N$ in $h^8N$ and change the unknown
to $\widetilde\Theta=\Theta-h^2\Lambda$. This exactly accounts for
the seventeenth row. Including the three free readout rows does not
affect the requested orders. The quartic and cubic terms are also
invisible through order six, since their parameters in (5) are
$O(h^4)$. We obtain the following strict enclosures.

| Center | Jacobian of the sixteen rows | $\Lambda-c$ |
|---|---:|---:|
| two | $(156.62279570,156.62279571)$ | $(-36.984093,-36.984092)$ |
| one44 | $(0.000000674387344960,0.000000674387344961)$ | $(919.334341,919.334342)$ |
| one32 with the quartic adjustment | $(156.60265706,156.60265707)$ | $(-73.720503,-73.720502)$ |

Here is the independent computation. First certify the original box.
The distance to the dyadic center is then at most
$2^{-180}/(1-2^{-60})<2^{-179}$ by the contraction estimate.
All subsequent computations use this smaller box. Square roots of
positive intervals are outward rounded by integer square roots of the
endpoint numerators times $2^{248}$, adding one to the upper integer.

At $h=0$ take $\ell=\theta=\widetilde\Theta=0$. Compute
$\xi-1>0$ by the positive root of the quadratic obtained from
$f+\lambda g=0$ in DOUBLE-CROSSING §10. In its notation the coefficients
in descending order are
$$
 t^4 v',\qquad t v'w+\lambda g d't^2v',\qquad
 4kw+\lambda g d'w .
$$
The two position vectors use §5 and
$Z_1=\zeta(B-rD-\text{basis constant})/(2p)$ with the internal
$D=[A^2/R]_+$. This is a true zero of the leading equations by §10
and the certified plane equation, independently of interval overlap.

The variables are
$\ell,k,\theta,\widetilde\Theta,p_+,L_+,z_{A+},z_{T+},z_{2+},z_{1+}$
followed by the six matching minus-position variables. Take the eight
rows (13) per position in the stated order. Along $z=z_0+hd$ expand
the two shapes $P,Q$ through order two. For each $n=2,\ldots,6$
solve the same seven-by-seven system (7) at the constant shapes
for the three coefficients of each correction and the scalar
remainder, with degree-six polynomial entries in $X$. Move higher
orders of the shapes to the right side. In a product of corrections
of orders $i,j$ retain
$$
  f_i g_j\bmod R\quad(i+j=n),\qquad
  u[f_i g_j/R]_+\quad(i+j=n+1)
$$
on the subtracted side, since $u=hR$. Apply the identical transfer
to the scalar label $4u^6-\omega$ as a function of the moving
shapes, through order four. This gives the quantities
$c_{\mathrm{shape}},\gamma,z_*,m_2^1$ in (10)–(14).

Replace $u$ by $hR$. For $C_h$ add the $u^2$ half-difference
coefficients with factors $h^{n-1}$ to $R$, as follows by long
division by $H=R^2+A$. Use (10) through order four in $A_h$ and
order five in $R_h$. In (12) subtract the fourteenth coefficient
times the full $H$, then use ordinary division by $R$, then subtract
the constant of the quotient times $R_h$. Apply (13) to the resulting
two coefficient polynomials. Terms of order seven in the input to (7)
can contribute to the raw residual at order three only without $u$,
so they are purely low. Orders through two in the low and through three
in the high residual suffice because of the final one-power division
in the high row. This justifies the truncation.

Denote the resulting sixteen rows by $\mathcal R(h,z)$, their
first coefficient along $z_0+hd$ by $a(d)$, and their second by
$b(d)$. The matrix $M$ of columns $a(e_j)-a(0)$ is the Jacobian
at zero because the equations are analytic there. Two interval
Gaussian eliminations give
$$
        d=-M^{-1}a(0),\qquad e=-M^{-1}b(d),\qquad J=-e_4 .
$$
The fourth coordinate uses counting from one. All divisions and
elimination pivots are guarded. As a separate consistency test
the recurrence recomputes the change at $X^{16},X^{17}$. The
respective changes in $J$ enclose zero and $1/4$. These tests
are independent of the base inequalities.

## 3. From a contact to universal shifts

For the center **two**, eliminate the five marking variables and
$k$ locally, and follow the resulting plane values
$\mathfrak l(t)$ and $\alpha(t,u)$. The tested determinants give
$$
 \partial_t\mathfrak l\ne0,\qquad
 \partial_u\alpha\ne0.
$$
For the second inequality the reduced (25) and $\alpha$ have the same
zero set and their derivatives in $N_{31}$ are $A_6/4$ and $k/4$.
They are therefore proportional to first order by a nonzero factor.
For **one44** the same argument gives $\partial_v\alpha\ne0$.

By (5) the scalar solve near $s'=h^2=0$ is
$\alpha-Js'+O((s')^2)=0$. Because $J$ is nonzero, $s'$ is analytic
in the target and positive on the nearby $\alpha J>0$ side. The
positive root $h$ there gives a real analytic reconstruction, including
the genuine fifth gate by (26). In particular this is a full-rank real
program, with regularity following by differentiation of its local right
inverse. The seven-gate reconstruction is analytic on both sides of the
plane by the tested nonzero moving-plane derivative and both nonzero
position guards. We may thus select rational $t_*,u_*$ arbitrarily close
to the two-system contact with $\mathfrak l\ne0$ and $\alpha<0$.
For the single 44 input choose rational $v_*$ on the $\alpha>0$ side.
These choices give simultaneous regular pure-power centers before any
input-dependent dilation.

Finally divide the uncentered first pair in §1 by $a s^{32}$. The
normalized input approaches $(X+t_*)^{32}$. The first normalized
remainder has norm at most $\epsilon$ and its effect after the second
shift and multiplication is bounded by a constant times $\epsilon$.
The operator is fixed and finite-dimensional. The second normalized
remainder has norm at most $\epsilon$ as well. Choose $\epsilon$
smaller than the simultaneous regular neighborhood radius divided by
the corresponding operator bound. Then choose $s$ sufficiently large
for the lower coefficients. The proof for degree 44 is identical.
Normalization here is only used in the proof. The actual construction
in §1 uses no change of the lower target other than invertible affine
input substitution.

For completeness the center **one32** gives an analogous assertion
without any second translation after allowing the independent quartic.
The transverse directions are $t$ for $\alpha$ and the quartic
coefficient $b$ for $\mathfrak l$. The latter does not affect $\alpha$.
Choose rational $t,b$ just off both equations on the $\alpha<0$ side.
For centered $P$ replace the lower input by
$P(s(X+t))+a s^{32} b(X+t)^4$. The same normalized limit argument
applies. This additional quartic need not preserve the minimum cost
for every input. The cost-preserving alternatives and general open-gap
qualification are given in [the closure proof](UNIVERSAL-DIVISOR.md).
## 4. Arbitrarily close actual lifts of specified remainder pairs

Return to the normalized convention of [the main theorem](UNIVERSAL-DIVISOR.md).
After fixing any $R_1,R_2$ in (1), one can make both programs
actual by arbitrarily small changes of the two translations alone.
In (2) a small change of the single translation suffices.
In (3) small changes of the first translation and the quartic
are allowed. There is no uniformity in an unbounded remainder
in this last argument.

In fact the equation for the last scalar of DOUBLE-CROSSING can
be written, locally and exactly, as
$$
     \Theta(\sqrt{\delta},v,\delta^2 a,\delta^2 b)
                                      -\delta\Lambda=0
$$
with $\delta=h^2$ and the notation of that reference. Its
left side is analytic through $\delta=0$ by evenness, with
value $\alpha$. For the specified lower entries, however large,
the active derivative of $\alpha$ with respect to $u$, $v$
(the single translation), or $t$ respectively stays nonzero by
the same high equations. These derivatives only see entries from
31 up. Thus one can solve for that translation at small
$\delta>0$ by the implicit function theorem. For the two steps
of (1), first perturb $t$ to the actual side of the seven-product
test. The solve for $u$ is unaffected by this independent choice
when it is small. In (3) choose the quartic slightly off its
plane and then take $\delta>0$ small enough. The solution for
$t$ tends to its initial value since $\alpha$ is independent of
the quartic. The seven-product inverse remains real and regular.
This argument does not use a bound for $J$ on all the lower
entries. It gives no prescribed side in the last translation
and requires no genericity in the remainders.

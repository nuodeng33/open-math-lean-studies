# Global two-shape range and unrestricted projections

Use the notation of [DOUBLE-CROSSING](DOUBLE-CROSSING.md).
All targets are centered monic of degree 56.

## 1. Quantifiers

Let $k_c$ be the unique zero in $(0,1/6)$ of
$$
       256k^4-176k^3+64k^2-14k+1,
$$
and put $r_{\max}=r(k_c)$ with $r(k)$ as in §5 of DOUBLE-CROSSING.
Recall that $r$ is determined by $R,A$ and $B_6,B_5$ and does
not involve $Y_{38}$.

**Theorem.** Fix $(Y_i)_{33\le i\le54,\ i\ne38}$ in an open dense
subset of the region $A_6\ne0,\ r<r_{\max}$. The 25 coefficients
$(Y_i)_{5\le i\le30,\ i\ne17}$ can be prescribed arbitrarily.
There is then a nonempty open set of choices of the three entries
$$
                        Y_{31},Y_{32},Y_{38}
$$
such that for every choice in this set the six entries
$Y_0,Y_1,Y_2,Y_3,Y_4,Y_{17}$ are allowed arbitrary real values.
Every resulting polynomial has an actual eight-product program
of history 55. The open set of triples may also be taken in common
over any prescribed compact set of the 25 intermediate entries.

**Corollary without a range restriction.** Fix the 20 entries
$(Y_i)_{33\le i\le54,\ i\notin\{38,40\}}$ in a dense open subset
of their entire Euclidean space, and the same 25 other entries
arbitrarily. There is a nonempty open set of choices of
$$
                      Y_{31},Y_{32},Y_{38},Y_{40}
$$
with the same simultaneous six-coordinate conclusion. This too
is uniform on any prescribed compact set of the intermediate entries.

Indeed $Y_{40}$ changes $B_5$ at rate $1/4$ and leaves $A,B_6,D$
fixed, so changes $r$ at rate $1/(4A_6^2)$. The projection of the
stated open dense set on dropping $Y_{40}$ is therefore open and
dense since $A_6\ne0$ is open dense. The strict inequalities in
the scalar crossing persist for all sufficiently small changes of
$Y_{40}$ as well.

The [replay of all six checks](paired-replay.txt) includes the
two resultants used below. These are simultaneous real coverage assertions. They leave the
three or four displayed coordinates to be chosen and do not prove
density in the original 55-dimensional coefficient space.

## 2. A single hyperplane with no numerical hypothesis

The global criterion in §10 of DOUBLE-CROSSING does not use either
a point inclusion calculation or a numerical certificate.
Its inputs are the algebraic identities (7)–(14), (17)–(19),
the fifth-gate argument (21), and the explicit nonzero derivative
checks in §10 itself. The symbolic manipulations in
[paired_identity.py](paired_identity.py) are in the rational function
field, with a first derivative in the shape variable at zero.

In fact the same argument works whenever $0<k<1/6$,
$r=r(k)$, $r'(k)\ne0$, and
$$
 \lambda>m(k)=
 \frac{64k^2(1-2k)^2(1-6k)}
 {(1-4k-8k^2)(16k^2-4k+1)},
$$
provided the solution $\xi>1$ does not annul
$$
                   (4k-1)^2(8k-1)(\xi-1)-1 .                       \tag{A}
$$
The determinant, $\gamma,d_B,a_*,m_*-1$, and the nonzero
factors of $u_\ell$ and $U_C^*$ in §10 retain their required
nonvanishing in the enlarged interval. In particular
$64k^3-24k^2+8k-1$ is increasing and still negative at $1/6$.
The monotonicity of $-f/g$ used there is valid throughout this
interval. The limiting condition $\lambda=m(k)$ or an exceptional
zero of (A) can be approached by perturbing $\lambda$ while
maintaining (25), if only closure is desired.
The uniform crossing theorem in the remaining sections uses in
addition the strict nonzero quadratic coefficient at a common
base in §11 of DOUBLE-CROSSING.

## 3. Coincidence of the two hyperplanes for all $r<r_{\max}$

The derivative formula in §10 shows that $r(k)$ increases from
$-\infty$ to $r_{\max}$ and then decreases to $-\infty$ on
$(0,1/6)$. Indeed the indicated quartic is strictly decreasing there,
since its second derivative is positive and its first derivative
is negative at $1/6$. Also $k_c<1/8$ and $r(1/8)=1/3$.
Write $k_1<k_2$ for the two analytic inverse branches. This ordering
can differ from that used at (15). Set
$$
 u(k)=-\frac{16k^2+16k-3}{8k^2+4k-1},\qquad
 v(k)=\frac{(8k^2-8k+1)(32k^2-15k+2)}
                  {8k(2k-1)^3(6k-1)} .
$$
These are precisely $u_B(k)$ and $r(k)u_B(k)+u_D(k)$ in (27).
For $u_i=u(k_i),v_i=v(k_i)$ we have
$$
   u_1\ne u_2,\quad v_1\ne v_2,\qquad
   \lambda_0(r)=-\frac{u_1-u_2}{v_1-v_2}>
                        \max\{m(k_1),m(k_2)\}.                     \tag{B}
$$

Here are exact details for (B). Write
$\partial q=(q(k)-q(t))/(k-t)$ and clear denominators in the
three expressions below and keep their reduced numerators.
$$
       \partial r,\qquad \partial v,\qquad
                    \partial u+m(k)\partial v .
$$
The resultants in $t$ of the first with the second and third
respectively have degrees 24 and 33 in $k$. After deleting endpoint
factors their counts of distinct real zeros are respectively
zero on $(0,1/8)$ and zero on $(0,1/6)$.
[The rational check](paired_range.py) computes these two resultants
and counts by exact univariate arithmetic. Since $k_1<1/8$ the
first excludes equality of the two $v_i$. The second excludes
equality of $\lambda_0$ with either $m(k_i)$, using the appropriate
ordering of the pair. The numerator of $\partial u$ is proportional
to $16kt-2k-2t+1$, strictly positive in absolute value there.
The strict signs in (B) follow by continuity from $r=1/3$,
where the same script checks them on a rational isolating interval.
This proves (B) throughout the connected range.

Consequently each $k_i$ supplies a unique $\xi_i>1$ at
$\lambda=\lambda_0$, by the monotone formula in §10.
The inverse is analytic in $r$ by strict positivity of the derivative.
Condition (A) can fail only on a proper real analytic zero set of
$r$, since it is nonzero on both branches at $r=1/3$.

## 4. Top data and the nondegeneracy conditions

For given 21 top entries as in the theorem and $A_6\kappa\ne0$,
$Y_{38}$ alone adjusts $t_*$ at rate $1/(4\kappa)$.
In fact $B_4$ and $r$ do not change. Recall
$$
     d_0=\sigma D_D=A_6((D_D)_3-t_*(D_D)_4),\qquad
     (D_D)_4=A_6^3,\qquad \Delta=A_6^2\kappa .
$$
Thus one can and does set $d_0/\Delta=\lambda_0$.
This is exactly equation (28) of DOUBLE-CROSSING. Choose $Y_{31}$
for any $Y_{32}$ by (27) at $\alpha_1=0$.
Now $\alpha_2=0$ as well. Equivalently each shape satisfies (25).
The common limiting marked solutions use only the formulas in
§§5 and 10, with the coordinates of the polynomial
$Z_1=\zeta(B-rD-\text{constant})/(2p)$. Their Jacobians are
nonsingular by §10. The full derivative in $Y_{38},Y_{31}$
has rank two as in §11 since $v_1-v_2\ne0$.
For the fifth gate impose the nonvanishing of (26).

It remains to justify that the fifth rank and the nonzero quadratic
coefficient in §11 hold on a dense open set of the whole range.
The 21 top entries have independent real coordinates given by
$$
 R\text{ below its two leading rows},\quad
 A,\quad r,\quad\kappa,\quad B_6,\quad
 (Y_{35},Y_{36},Y_{37}),\quad(Y_{33},Y_{34}) .
$$
Here $R$ supplies six coordinates, $A$ seven. The changes of
coordinates are rational with rational inverse for $A_6\ne0$.
For example $B_6$ and $r$ determine $B_5$, then $\kappa$
determines $B_4$, and the three raw entries give the remaining data
once $Y_{38}$ is chosen. All operations are triangular divisions by
monic powers of $R$, with nonzero scalar denominators as indicated.
The locus $\kappa=0$ has empty interior.

The two inverse roots $k_i$, the positive square roots $p_i$,
the positive and negative $L_i$, and $\xi_i$ are real analytic
functions of $r$ alone on the full interval $r<r_{\max}$,
even across an excluded zero of (A).
Everything else used for (26) and for the quadratic coefficient
comes from rational operations in the displayed coordinates and
these functions. Indeed one obtains the quadratic coefficient by
three evaluations at increments $0,4,8$ of $Y_{32}$, with the
compensating changes of $Y_{31}$. At each point the two required
Taylor coefficients are obtained by the finite polynomial
recurrence (6)–(8) through order six and two linear solves with
the Jacobian of (13). The seventeenth direction contributes through
the full division of $X^{17}$ by powers of $R$. One may take all
intermediate entries zero for this test, since the quadratic
coefficient is independent of them by §11. The calculation requires
no inverse solving at nonzero scale and no choice of fifth-gate
square root.

After clearing finitely many denominators, both tests thus have
numerators which are polynomials in the other coordinates with
coefficients real analytic in $r$ on one connected interval.
In particular the cleared numerators extend across both signs of
$A_6$ and $\kappa$ and across any exceptional value in (A).
They are nonzero at the data (15) by the rank in §7 and the
strict second-difference bound in §11. Hence each is nonzero on
a dense open set of the full parameter space by the identity
principle for real analytic functions.

## 5. Conclusion

The proof of §11 now applies at every retained top choice.
The only remaining dependence on the arbitrary 25 intermediate
entries is through lower terms of the scalar quadratic and the
local analytic neighborhoods. Choose $Y_{32}$ avoiding a vanishing
difference of the two $c_i$, or take it sufficiently large for a
compact family of lower entries. The two gradients in $Y_{38},Y_{31}$
allow opposite signs of the two $\alpha_i$ ordered by the $c_i$.
The intersection with the quartic exterior then covers the entire
six-dimensional real fiber, with all products real and the final
scale strictly positive.

## 6. Three selectable entries on an unrestricted dense open base

If the intermediate coefficients are also allowed to be general,
one need not leave $Y_{32}$ unspecified. There is a dense open set
in the **entire 46-dimensional space** of the entries indexed by
$$
                     \{5,\ldots,54\}\setminus\{17,31,38,40\}
$$
such that a nonempty open set of triples $(Y_{31},Y_{38},Y_{40})$
allows the same arbitrary six remaining real values.

Indeed before projecting out $Y_{40}$, retain $Y_{32}$ as one more
given entry in §1. For every good choice of the top data and every
prescription of the 25 intermediate entries there are at most two
excluded values of $Y_{32}$, by the nonzero quadratic coefficient.
On all other values the remaining two entries $Y_{31},Y_{38}$ may
be chosen on an open set in the same proof. The good choices
including $Y_{32}$ give a dense open subset of the 47-dimensional
region with $A_6\ne0$ and $r<r_{\max}$ by continuity and the
fiberwise finite exclusions. Projecting out $Y_{40}$ now proves
the assertion as in §1.

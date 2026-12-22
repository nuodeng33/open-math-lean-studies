# Two opposite poles of one history at a tangency of the high projection

Use [JOINT-PLANE-56](JOINT-PLANE-56.md) (1)–(3), including the
letter $L$ for the moving register that limits to $X^3$.
Keep $t=z_0\ne0$, $z_{30}>0$. All targets are centered monic.
Write
$$
      h=(b,a,K),\qquad b=N_5,\quad a=N_6,\quad K=(N_7,\ldots,N_{54}),
      \qquad (A,B)=(N_4,N_3).
$$
An upright $e_j$ denotes $X^j$. Use the row convention for
derivatives and the determinants $b_i,a_i$ of that note, with
$J_f$ the 49 rows for $f(z)=g(z,X^3)$. In particular
$$
 b_{54}=\det(J_f,e_6-2t e_5),\qquad
                  b_{56}=\det(J_f,e_5).
$$

**Theorem.** Prescribe the first **48** parameters $z_0,\ldots,z_{47}$
generally over the reals. Thus all products in (1) and the two
high readouts on $J,T$ are prescribed at the central value
$L=X^3$. As the readout $z_{48}$ on $H$ varies, $b_{54}$ is a
**cubic** with at least one real simple zero. At *each* real
zero $z_*$ write $h_*=f(z_*)$. These points are explicitly
excluded by the nonzero determinants in the usual two-family test.

1. On a neighborhood of $h_*$, histories **54 and 48** in
   arbitrarily small neighborhoods of this parameter cover
   every $(A,B)$ in closure. Away from the local central
   hypersurface $h=f(z)$ this coverage is exact with real
   products. On that hypersurface the conclusion is in closure.
2. On a **whole side** of the high hypersurface in this neighborhood,
   **54 alone** gives actual real programs for all $(A,B)$.
   For each such fixed $h$ one connected curve of 54 data
   suffices, and for each $A$ the two ends of this curve
   supply opposite infinite limits of $B$.
3. The projection of the simple tangencies to $K$ contains
   a real open set. Point 2 includes an open interval in $a$
   at each nearby $K$ with one-sided $b$ ranges.
   Selecting a real zero of the cubic does not alter
   **any coefficient at degree 11 or higher** of the central output.

The main inputs are a forced drop of one in a readout degree
and the odd local degree of a scalar equation at the critical
projection. No assignment of the four products at the actual
central space is assumed. These assertions are not global
coverage over *all* high blocks.

## 1. Why the normal determinant is cubic

Set $y=z_{48}$. The only dependence of $f$ on this parameter
is addition of $yH$. The affected derivative rows are the
first five, with linear parts $-e_9,e_8,e_7,e_6,e_5$.
Replace row 3 by row 3 minus $2t$ times row 4 (indices
starting at zero). Its linear part is the last determinant
row, so remove that multiple of the last row. This gives
degree at most four in $y$.

At $L=X^3$, put $d=z_9$, $e=z_{10}$. With terms of degree
at most eight suppressed,
$$
             T=H(e_4+t e_3+d e_2+e e_1)+O(X^8).
$$
In the top five drops
$$
 Z=T^4+\sigma T^3 H+O(X^{48})
$$
for some scalar $\sigma$, since the two terminal operands
are each $T^2$ plus a multiple of $TH$ modulo $\Pi_{20}$.
Thus
$$
 \begin{aligned}
 Z_{54}&=4T_{12},\quad Z_{53}=4T_{11},\\
 Z_{51}+tZ_{52}&=4(T_9+t T_{10})+
                          12T_{11}T_{12}+6t T_{12}^2,\\
 T_{12}&=H_8-t^2+d,\qquad T_{11}=H_7+tH_8-td+e,\\
 T_9+t T_{10}
      &=H_5+2tH_6+(d+t^2)H_7+(e+td)H_8-et^2 .
 \end{aligned}                                                     \tag{1}
$$
Keep $t,H_8,H_7,H_5+2tH_6$ fixed. Formula (1) gives a
nonzero relation on the variations of rows $54,53,52,51$,
with coefficient one on row 51. This relation holds on the
modified row 3 and every row from 5 on, including the $y$
row. In the coefficient of $y^4$ the other four differentiated
rows are supported in degrees at most nine and the final row
also satisfies this relation. Hence that coefficient vanishes.

Section 5 proves exact degree three and simplicity generically.
It also verifies that the guards used below hold at all three
complex roots. Since the degree is odd, every general real
choice with the prescribed strict conditions supplies a real
tangency. This argument uses an entire free readout line,
rather than just a local choice of a central point.

## 2. The tangency in the $(N_6,N_5)$ plane

Let $J_f'$ omit the first derivative row. At each real
zero use the guards
$$
       \det(J_f'|_{7:54})\ne0,\quad b_{56}\ne0,\quad a_{54}\ne0 .
                                                                    \tag{2}
$$
The notation $7:54$ here includes both endpoints. On solving
the central equations for $K$ with $t$ free, write the
other two high entries as
$$
                         a_0(t,K),\quad b_0(t,K)
$$
in degrees six and five, respectively. Here $b_0$ is a function,
not a normal determinant. We have $a_0'\ne0$, with primes
denoting $t$ derivatives at fixed $K$, by $b_{56}\ne0$.
The central surface is thus a graph
$$
             b=b_0(t_a,K),\qquad a_0(t_a,K)=a .
$$
The projected equation for a high displacement by
$v(e_6-2t e_5)$ at this center is
$$
                b=\psi(t,a,K):=b_0(t,K)-2t(a-a_0(t,K)).
$$
At $t=t_*,h=h_*$, $\partial_t\psi=b_0'+2t a_0'=0$ by
$b_{54}=0$. The further guard, verified in §5, is
$$
            \partial_{tt}\psi=b_0''+2t a_0''+4a_0'\ne0 .           \tag{3}
$$
The corresponding first derivative of the 48 projection is
$b_0'-5t a_0'=-7t a_0'\ne0$. In particular $b_{48}\ne0$.

The simple roots in $y$ give a smooth 48-dimensional incidence.
Its projection to $K$ is submersive provided
$$
                          b_0''+2t a_0''+2a_0'\ne0 .               \tag{4}
$$
Indeed this is the derivative of the actual tangency condition
$b_0'+2t a_0'=0$ on the central $K$ fiber. The distinction
between the two coefficients $2$ and $4$ is essential.
Section 5 checks (4) also.

## 3. A scalar equation with two opposite poles

For 54 use $L=X^3+q(e_6-2t e_5)$. Prescribe $K$ in its 48
high rows as before, now keeping $t,q$ free. This gives
analytic functions $\bar a(t,K,q),\bar b(t,K,q)$ for the
two rows from $g$ alone. Before dividing by $q$ use $v$ as
the coefficient on $e_6-2t e_5$. The exact high equations are
$$
        v=a-\bar a,\qquad
        b=\bar b-2t(a-\bar a).                                      \tag{5}
$$
The derivative in $q$ of the rightmost expression is nonzero
at the central tangency, since the normal at that point within
the two remaining rows is $(1,2t)$ and $a_{54}\ne0$.
Equivalently eliminate the 48 upper rows of the $q$ column by
$J_f'$ and apply this normal to the result. Hence (5) gives
analytic $q=q(t,h)$ and $v=v(t,h)$ on a fixed small interval
around $t_*$ for all nearby high data.

At $h_*$ the function $q(t,h_*)$ has an exact double zero by
(3). At general nearby $h$ its zeros are precisely the roots
of $b=\psi(t,a,K)$ in the interval, with
$v=a-a_0(t,K)$ there. All sign conclusions below are for
sufficiently small fixed intervals. Write $l(t,h)$ for the
function $l$ in JOINT-PLANE-56 evaluated on the just obtained
parameters. The last scalar equation after clearing the pole is
$$
             q(t,h)(B-tA-l(t,h))-v(t,h)=0.                         \tag{6}
$$
Every root with $q\ne0$ is an actual program, by setting the
last $L$ readout equal to $v/q$. If a root has $q=0$ then
$v=0$, the prescribed high block is central and every low pair
is in closure by fixing the central coefficients and taking
$q$ to zero with the chosen *finite* low readouts.

On the side of the central graph where
$$
             (b-b_0(t_a,K))\,\partial_{tt}\psi(t_*,a_*,K_*)>0,
$$
the two roots of $b=\psi(t,a,K)$ exist on opposite sides
of $t_a$. Indeed at $t_a$ the value of $\psi-b$ has opposite
sign to the curvature, and at both endpoints of the fixed
interval the signs are those of the curvature, by (3) and
continuity. Shrink the interval so the curvature never vanishes.
The two roots are simple. The quantities $v$ at them have
opposite signs by strict monotonicity of $a_0$. Between these
roots $q$ does not vanish. Consequently (6) has an interior
solution for **every** $A,B$, and the actual cubic readouts
$tA+l+v/q$ run between opposite infinities. This proves
the one-sided conclusion of the theorem.

More generally the two-pole proof does not need a local
tangency. It works for any fixed high block for which a
continuous solution of (5) on a closed parameter interval
has $q=0$ and opposite nonzero $v$ at the two ends and has
admissible 54 data whenever $q\ne0$. An intermediate simultaneous
zero of $q,v$ gives the central closure statement. In the
absence of such a zero the intermediate value argument gives
actual evaluations of the entire low plane. The same argument
applies to a 48 branch when the last readout is $v/q$.

## 4. The other side, uniformly in both low entries

Suppose there is a sequence of nearby high blocks tending
to $h_*$, with a missed pair $(A,B)$ on each block. On bounded
sets of $A,B$, (6) has a root by the implicit function theorem.
Indeed for $h=h_*$ the central root at $t=t_*$ satisfies
$q=q_t=v=0$, while $v_t=-a_0'\ne0$. This works uniformly
on any compact set. We can thus suppose
$R=(A^2+B^2)^{1/2}\to\infty$ with
$(A/R,B/R)\to(\alpha,\beta)$.

If $\beta=t_*\alpha$, divide (6) by $R$. Its left side
converges uniformly to
$$
                           q(t,h_*)(\beta-t\alpha).
$$
This has an odd zero of order **three** at $t_*$, so a real
root persists. No derivative bound on a selected inverse is
needed at this scaled limit.

If $\beta\ne t_*\alpha$, use 48. The regular high projection
$b_{48}\ne0$ solves
$h=g(z,L_{48})+vU_{48}(z,q)$ for $z,v$ with $q$ free
near zero, as in JOINT-PLANE-56 (7). Its remaining equation is
$$
          q(B/R-t A/R-l/R)-v/R=0 .
$$
At the limit it has the simple root $q=0$ because its derivative
is $\beta-t_*\alpha$. Again a real root persists. In either case
a zero with $q=0$ requires $v=0$ at finite $R$ and is accounted
for in closure. This contradicts the missed sequence, and
proves point 1 of the theorem. The argument establishes actual
evaluation off the local central hypersurface. It does not
claim regularity of every root produced by persistence of the
cubic zero.

## 5. Algebraic verification

Run [pole_fold_54.py](pole_fold_54.py) beside [joint_plane_56.py](joint_plane_56.py). See [the replay](pole-fold-54-replay.txt). This uses the **first**
existing 49-parameter test of JOINT-PLANE-56, with its last
$H$ readout now free. Work modulo 1009 with the original
squared spacing coordinate. The degree bound of §1 is
symbolic. Interpolation at five values gives
$$
                  b_{54}(y)=14y^3+430y^2+633y+351.
$$
Its three distinct roots are $296,565,838$. In order the tests
at these values are

| $y$ | minor on $7,\ldots,54$ | $a_0'$ | half (3) | projected $q$ derivative in (5) |
|---:|---:|---:|---:|---:|
|296|530|593|292|840|
|565|725|876|329|52|
|838|157|835|468|786|

Subtract the third column from the fourth to obtain half (4).
The slope and the high minor give $b_{56}\ne0$. To verify the
table solve the 48 rows along a unit change of $t$. Use the
resulting tangent vector to perturb the original chart at
offset 64. Rows at offset 128 give the quadratic coefficient.
The normal annihilating $J_f$, normalized to one at degree
five, cancels the unknown second-order changes of all the
parameters used to hold $K$ fixed. Thus its value on that
quadratic coefficient is $(b_0''+2t a_0'')/2$. Its value
on the 54 perturbation column gives the last displayed entry.

The identities of §1 and the table prove the generic
assertions simultaneously. Invert the cubic leading coefficient
and discriminant, and work in the resulting finite cubic
algebra. The high determinant is a unit after inverting its
norm, which is nonzero by the three evaluations. Do the same
for the remaining denominators and open tests. Thus all
three roots have all the stated properties over a nonempty
algebraic open in characteristic zero. The positive spacing
requirement is a real open condition and the cubic has a
real root at every real point in this open. No numerical root
is used in the argument.

## 6. Where the two first-order directions coincide

There is a useful extension of the paths themselves through $t=0$.
Use the letters $c,d,m,e,\lambda$ of JOINT-PLANE-56 §2 for
the auxiliary octic of history 48. Write
$$
 \begin{gathered}
 c=c_0-\lambda,\qquad d=d_0-5t\lambda,\qquad
 e=7t\lambda^2+e_1\lambda+e_0,\\
 C_0=X^8+2tX^7+c_0X^6+d_0X^5 .
 \end{gathered}
$$
All the subscripted coefficients are polynomials in the
central data. With $\lambda=-1/(7tq)$ the same formula becomes
$$
       L_{48}=X^3+
         \frac{q(X^6+5tX^5)+7t q^2 C_0}{1-e_1 q+7t e_0q^2}.
                                                                    \tag{7}
$$
It is analytic through $t=0$, with no relation between the
rates of $t$ and $q$. At $t=0$ and small nonzero $q$ the
polynomial is realized by **54**, with parameter $q/(1-e_1 q)$.
Thus the two-family implementation remains exact there.
At $q=0$ use closure as before.

Here is a sufficient criterion at a point with $t_*=0$.
Assume the high minor and $a_{54},b_{56}$ in (2) are nonzero
and $b_{54}=0$. In particular $a_0'\ne0$ and $b_0'=0$.
If
$$
                (b_0''+4a_0')(b_0''-10a_0')<0                     \tag{8}
$$
the two histories cover every low pair near this high block,
exactly off the central graph. Indeed at $q=0$ the two
first-order directions and their perturbation columns agree.
Thus (5) is solvable locally also for the extended 48 path,
by using all entries of (7) in the high equations. More
explicitly the extra variable $v$ now also affects degrees
seven and eight through $vU_{48}(z,q)$. At the central point
$v=q=0$ the derivative of this term in the 48 highest rows
is zero. Solve those 48 rows together with row six for the
remaining 48 parameters and $v$, then row five for $q$.
At $q=0$ the scalar equation on this path reduces to
$$
                    b=b_0(t,K)+5t(a-a_0(t,K)).
$$
Its second derivative at the stationary contact is
$b_0''-10a_0'$. Thus (8) gives exactly opposite favorable
sides in the two-pole argument. On the 48 path an intermediate
solution with $t=0,\ q\ne0$ may switch to 54 by (7).
This criterion at $t=0$ is conditional and no prevalence
of the strict inequality is asserted.

## 7. A boundary test using every projected solution in a region

There is a version for a fixed $h$ without choosing any high
inverse. Take one of the three paths on an allowed side of $q=0$
and put
$$
  \mathcal F_h(z,v,q)=g(z,L_i)+vU_i(z,q)-h\in\mathbb R^{50}.
$$
Suppose a bounded open domain in the 51 variables $z,v,q$ has
closure in the regular domain of these formulas, with $z_{30}>0$
and $q$ restricted to that side including zero. Require a
piecewise smooth boundary, with all boundary zeros of $\mathcal F_h$
in the relative interior of its flat $q=0$ part. Thus there is
no high match on the other part of the boundary. Require ordinary
real implementation in the interior. A simultaneous $q=v=0$
match gives the central closure statement immediately. Otherwise
assume all the solutions on the flat part have invertible
50-variable Jacobian for
$$
                         (z,v)\longmapsto f(z)+v u_i(z).          \tag{9}
$$
This is the *full* projected derivative, including $v\,du_i$.
A sufficient condition for actual coverage of every $A,B$ is
$$
      \sum_{\substack{\mathcal F_h=0\text{ on flat face}\\ v>0}}
              \operatorname{sgn}\det D_{z,v}(f+v u_i)\ne0 .        \tag{10}
$$
The same test with $v<0$ works as well. For an unoriented test
an odd number of roots in either sum suffices.

Indeed augment $\mathcal F_h$ with the scalar
$q(B-tA-l)-v$. This gives a map into $\mathbb R^{51}$
nonvanishing on the boundary **for every** $A,B$.
Normalize there to the sphere. Its degree at the negative
last coordinate pole is (10) up to a single orientation
sign, because all the contributing zeros are on the same
flat face and its last component there is $-v$. They are
finite by compactness and regularity. Nonzero degree forces
an interior zero. No information on the signs of the last
component on the nonflat faces is needed. The hypotheses
and degree persist for nearby $h$ by compactness and local
inversion at the boundary points. The argument works with
several components and with singular high matches in the
interior. It does not require continuing any chosen inverse.

The one-sided conclusion in §3 is an instance. At fixed
favorable $h$ take a small collar of the solution between the
two simple projected roots, with $q$ of the sign occurring
between them. The other 49 coordinates can be isolated in a
tube by the implicit solves in (5). On $q=0$ the roots are
regular by the nonzero $t$ derivatives of $\psi$ and have
opposite signs of $v$. There is just one contribution to (10).
One can instead apply (10) in any region where the high
boundary conditions can be controlled directly. Absence of
an uncontrolled boundary at infinity is essential in extending
this test beyond bounded domains.

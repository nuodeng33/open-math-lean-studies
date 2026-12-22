# Exact real windows for two quartic limits at six products

Fix real data
$$
 H=t^8+\sum_{i=2}^6 y_i t^i,\qquad
 W=3t^6+pt^5+mt^4+wt^3+ht^2+jt+k,\qquad
 \mu=m+p^2/12-2y_6 .
$$
This note resolves real solvability of the two limiting systems in
[the quartic conic calculation](QUARTIC-CONIC-32.md) at **all**
labels. The tests include the split conic and both types of zero
pivots. The main examples are as follows.

* If $\mu<0$, each sign of $q$ gives a real B solution. For fixed
  $H$ and even for fixed $\mu<0$, general labels give at least two
  regular real six-product programs after lifting.
* If $H=t^8$, $p=w=h=j=0$ and $m>0$, the exact set missed by both
  limiting systems is
  $$
              0<k/m^3<\kappa,\qquad
      0.0757312606859426<\kappa<0.0757312606859427.
  $$
  The endpoint $\kappa$ has degree 17 over the rationals. The
  interior gap persists under sufficiently small perturbations of
  **all** labels. Outside the closed interval there are at least two
  regular B lifts, with no generality restriction.
* If $H=t^8$, $p=m=w=j=0$ and $h>0$, the exact missed set is
  $$
                   2<k/(h/3)^{3/2}\le 3\sqrt3-2 .
  $$

The conclusions about gaps concern just the two specified limits.
The first-layer parameters vanish in the weighted limit. Other
six-product solutions may use nonzero first-layer parameters, a
different chart or a different scale. These tests give no obstruction
to density for six products.

## 1. Polynomial construction of the tests

Let $D=t^2+dt+e$, $M$ be a monic cubic, $N=qt^2+nt+n_0$ and
$\deg V\le 1$. The two expressions for $Y$ are
$$
 \begin{array}{ll}
 \mathrm B & D(M^2-N^2+\beta)+V(M+N),\\
 \mathrm C & D(M^2-N^2+\alpha D+V)+\beta M .
 \end{array}
$$
In C put $n_0=0$. A constant shift of $N$ can be absorbed in
$\alpha D+V$ since $N-qD$ is linear or constant. This works for
the simultaneous variations of $D,N$ with slopes $1,q$ as well.
Set $G_D=\partial_D Y+q\partial_N Y$, $G_M=\partial_M Y$ and
require
$$
   [t^i]\big(Y-H\big)=0\quad (2\le i\le7),\qquad
   G_D+(t+\ell)G_M=W .                                          \tag{1}
$$
Write $U_i,T_i$ for the coefficients in the second equation,
left side minus right side, in B and C respectively. Put $L=3d+p$.

In B choose $P=M+N=t^3+(q-d/2)t^2+bt+c$. Monic division yields
$$
 J=[H/P]_+,\quad M-N=[J/D]_+,\quad V=J-D(M-N),\quad
 \beta=[t^2]\big(H-PJ\big).
$$
The bracket denotes the polynomial quotient. This is triangular
because $Y=PJ+\beta D$ and the remainder upon division by $P$
has degree at most two. In C solve successively for the quadratic,
linear and constant coefficients of $M$, then for $\alpha$ and
the linear and constant coefficients of $V$, with pivots
$2,2,2,1,1,1$.

In both charts the leading third-layer row is automatic, and the
next three rows are equivalent to
$$
 \ell=p/2,\quad q^2=L^2/12-\mu,\quad Le=E,\quad
 E=-4y_5+3y_6(d-p)+5d^3/2-dm-dp^2/2+mp+2w .                  \tag{2}
$$
In B the derivatives in $e$ of $U_2,U_1,U_0$ are respectively
$L(-L/12+p/12+q/2),Lb/2,Lc/2$. Thus we may replace $Le$ by $E$
even at $L=0$ subject to (2). Write
$$
 U_2=H_0+q((2q+p)b-2c)
$$
where $H_0$ is independent of $b,c$. In $U_1$ and $qU_0$ replace
$2qc$ by $H_0+q(2q+p)b$. Both rows are affine in $c$, with slopes
divisible by $q$. Call the results
$$
 F=(L/2)b^2+f_1 b+f_0,\qquad G=-qb^3+g_2 b^2+g_1 b+g_0 .
$$
When $q\ne0$, equations (2), $F=G=0$ and the indicated value of $c$
are equivalent to (1).

In C put $\Phi=-4L(T_1-dT_2)$ and $N_*=L^2T_2$, replacing $e$ by
$E/L$ before simplifying. The results are polynomials. For $L\ne0$,
$T_0-eT_2$ solves for $\beta$ with pivot $L/2$, and $T_2$ is monic
quadratic in $n$ independent of $\beta$. The sextic $\Phi$ is
independent of $n,\beta,k$. The key comparison is
$$
 \Delta=f_1^2-2Lf_0,\qquad
 \operatorname{disc}_n N_*=4L^2(\Delta-\Phi/2).                   \tag{3}
$$

On $F=0$ with $L\ne0$, write $Z=Lb+f_1$, so $Z^2=\Delta$.
Expansion of $L^3G$ in $1,Z$ gives the following definitions
by exact polynomial operations.
$$
 \begin{aligned}
 q(\mathcal K-L^3k)&=q(f_1^3+3f_1\Delta)+Lg_2(f_1^2+\Delta)
                       -L^2g_1 f_1+L^3g_0,\\
 -L^3 S-q\Phi/2&=-q(3f_1^2+\Delta)-2Lg_2 f_1+L^2g_1.
 \end{aligned}                                                   \tag{4}
$$
All of $\Delta,\Phi,\mathcal K,S$ are independent of $k$ and even
in $q$. Use (2) to express them as polynomials in $L$ once the
labels are fixed. With $K=\mathcal K/L^3$ and
$T=S+q\Phi/(2L^3)$ this gives
$$
 G=q(K-k)-TZ,\qquad
 \mathcal R(L,q)=\operatorname{Res}_b(F,G)
    =(L/2)^3\{q^2(K-k)^2-\Delta T^2\}.                           \tag{5}
$$
The first formula in (5) is on $F=0$. The resultant follows by
multiplying the two values of $G$ and restoring the leading
coefficient factor.

For use at zero, denote by $P_i$ the coefficient of $L^i$ in
any polynomial $P$ after the conic substitution. Direct expansion
also gives
$$
 \begin{gathered}
 f_1|_{L=0}=E_0/2,\quad \Delta_0=E_0^2/4,\quad
 \Phi_i=(8-6i)\Delta_i\quad(i=0,1,2),\\
 \mathcal K_0=E_0^3/2,\quad \mathcal K_1=3E_0\Delta_1/2,\quad
 \mathcal K_2=0,\qquad H_0|_{q=0}=-2S|_{q=0}.                  \tag{6}
 \end{gathered}
$$
Here $H_0$ denotes the constant in the $U_2$ equation. The
[exact replay](quartic_windows32.py) checks these identities
directly from (1) by coefficient operations over the rationals.

## 2. A decision procedure including all singular labels

Call $L\ne0$ with $L^2>12\mu$ the exterior. On it use the test
$$
 \Delta>0,\qquad S>\frac{|q\Phi|}{2|L|^3},\qquad
 |K-k|<\sqrt\Delta\left(\frac S{|q|}-\frac{|\Phi|}{2|L|^3}\right).
                                                                    \tag{7}
$$

**Exterior lemma.** There is no exterior B solution exactly when
(7) holds everywhere on the exterior. Under this hypothesis C
also has no exterior solution exactly when $\Phi<0$ throughout.

Indeed as $d\to\pm\infty$ the leading terms from §1 give
$$
 \Delta/d^6\to 7/16,\quad \Phi/d^6\to-19,\quad S/d^4\to1/2,\quad
 \mathcal K/d^9\to31/8,\quad K/d^6\to31/216 .
$$
Thus (7) holds strictly near both ends since
$\sqrt7(18\sqrt3-19)>31$. The resultant has order 17 at each
infinite end and sign opposite to $d$. Fix one sign of $q$ and
approach a finite exterior point from the infinite end of its
ray. Initially
$$
                  \Delta>0,\quad T>0,\quad |q(K-k)|<T\sqrt\Delta.
                                                                    \tag{8}
$$
At a first failure of these strict inequalities, $\Delta,T$
are still nonnegative and the last inequality is an equality.
Equation (5) then supplies a real $Z$ and hence a B solution.
Conversely (8) rules out a root. Intersecting the two signs gives
(7). If (7) holds, (3) makes every exterior zero of $\Phi$ usable
in C, and $\Phi$ starts negative on each ray. This proves the lemma.
It also proves that **existence** of an exterior B solution is
equivalent to the existence of an exterior zero of
$\mathcal R(L,q)\mathcal R(L,-q)$, a degree-34 polynomial in $L$.
Any zero contradicts (8) for at least one sign, even if a real
root is first obtained farther out on the same ray.

**Negative $\mu$.** For each sign of $q$ there is a real B solution.
If that sign has none in the exterior, (8) holds on both rays.
Since $\Phi_0=2E_0^2$, the term $q\Phi/(2L^3)$ forces a sign change
in $T$ near zero unless $E_0=0$. Thus $\Delta_0=0$ and
$\Delta_1=0$ by positivity on both sides. Now $f_1=0$ at $L=0$,
and the derivative of $f_1^2-2Lf_0$ along that smooth conic branch
gives $f_0=0$ there. At $L=0$ equation (2) allows arbitrary $e$,
$F$ vanishes identically and $G$ is a real cubic with nonzero
leading coefficient. Each real root reconstructs an actual
solution of (1).

**Positive $\mu$.** Both systems fail exactly when (7) holds on
the exterior and $\Phi<0$ on the **closed** exterior $L^2\ge12\mu$.
At a turn $q=0$ we have $\Delta\ge0$ by continuity under (7).
If $\Phi=0$ there, C works by (3), including the double root.
If $\Phi<0$ there then $S>0$ at the turn. Otherwise analyticity
in $q^2$ gives $S=O(q^2)$, contrary to (7).
By (6) row $U_2$ cannot vanish there. This handles both turns.

For fixed labels other than $k$ and positive $\mu$, the missed
$k$ form a bounded interval, possibly empty or a single point.
All tests independent of $k$ are fixed and the last test in (7)
intersects bounded open intervals. Infinite intersections may
change endpoint inclusion.

**Zero $\mu$.** First require (7) and $\Phi<0$ throughout $L\ne0$.
If either requirement fails, a solution already exists.
Now $|q|=|L|/\sqrt{12}$, so (7) gives $\Phi=O(L^2)$.
Equations (6) imply $E_0=\Delta_0=\Delta_1=0$ and
$L^3\mid\mathcal K$. Define $\delta=\Delta_2\ge0$ and
$K(0)=\mathcal K_3$. Taking limits in (7) yields
$$
  \sqrt{12}S(0)\ge 2\delta,\qquad
  |K(0)-k|\le\sqrt\delta\,(\sqrt{12}S(0)-2\delta).               \tag{9}
$$
At the vertex $L=q=0$, equation (2) leaves $e$ arbitrary.
The two equations $E_0=0$ and $f_0|_{L=q=0}=0$ here fix $w,j$
with nonzero constant pivots. The latter follows from
$\Delta_1=0$ as above, along either linear branch.
Put $x=e-5p^2/36-y_6/3$. Substitution in the original C rows
before any division by $L$ gives
$$
 T_1-dT_2=0,\qquad T_2=n^2+3x^2/4-3\delta,\qquad
 T_0-eT_2=K(0)-k+3\delta x-x^3 .
$$
These rows are independent of $\beta$. On $|x|\le2\sqrt\delta$
the last cubic without its constant ranges over
$[-2\delta^{3/2},2\delta^{3/2}]$. Thus the additional condition
for both systems to fail is exactly
$$
                       |K(0)-k|>2\delta^{3/2}.                    \tag{10}
$$
In fact (9) and (10) force $\delta>0$ and $S(0)>0$, which
excludes B at the vertex by (6).

For rational input the script pairs each univariate polynomial
$P(L)$ with $P(-L)$ and counts roots in $L^2$ by exact real root
isolation. It discards turn factors for open rays, checks turn
values for the closed test and applies (10) separately.

## 3. Regularity on each fixed level and transfer to real products

For fixed $H$ consider the polynomial coefficient maps to
$(p,m,w,h,j,k)$ after pure elimination, with sources
$(p,L,q,e,b,c)$ in B and $(p,L,q,e,n,\beta)$ in C. Write $J_0$
for the ordinary determinant and $J_1$ for the determinant in rows
$1,\ldots,7$ of
$$
          G_D,\ tG_D,\ G_M,\ tG_M,\ t^2G_M,\ \partial_NY,\ \partial_VY .
                                                                    \tag{11}
$$
Give $p,L,q$ weight one, $e,b,n$ weight two, $c$ weight three,
C's $\beta$ weight five, and $y_i$ weight $8-i$. The output
weights are $1,\ldots,6$. The two determinants have weights
$11,11$ in B and $9,10$ in C, by homogeneity of the rows and
columns. At zero $y_i$ and all six source coordinates one,
$(J_0,J_1)$ equals $(-5/2,-64)$ and $(7/4,128)$ respectively.
With $q$ left free, both determinants in each chart have nonzero
remainders modulo $q^2-1/12$, irreducible over the rationals.
The replay displays all four remainders.

This proves simultaneous nonvanishing at some real point for
every choice of $y_i$, even on each prescribed $\mu$ level.
Take $L=R$, $q=\pm\sqrt{R^2/12-\mu}$, and remaining source
coordinates equal to $R$ raised to their weights. On dividing
out the determinant weights the limits as $R\to\infty$ are
the values just tested at $q=\pm 1/\sqrt{12}$. This works on
both linear components for $\mu=0$. For $\mu\ne0$ the conic is
irreducible. On each component the source and target level have
dimension five, and the exceptional locus $J_0J_1=0$ has
dimension at most four. Its image lies in a proper algebraic
subset of the level. Hence **every** solution for general labels
on that level is regular for both tests. Existence still needs
the real tests in §2.

For clarity, write $t=X^4+aX^2+b_*X$, $z=\theta X$. Then
$z^4=\theta^4 t-a\theta^2 z^2-b_*\theta^3 z$. In these coordinates
add $zD_1+z^2D_2+gz^3$ to $D$, and add to $M$
$$
 zM_1+z^2M_2+z^3\{(g+A_1B_2+A_2B_1-2A_1A_2)t+\ell\},
$$
where $\deg D_i\le1,\deg M_i\le2$, $A_i=[t]D_i$ and
$B_i=[t^2]M_i$. Move $N$ along with $qD$ and allow independent
$z,z^2$ coefficients in both $N-qD$ and $V$. Read the pure
slots $2,\ldots,7$, the first and second slots $1,\ldots,7$
and the third slots $0,\ldots,6$ modulo
$\langle 1,X,X^2,t\rangle$. This is a triangular change of
coordinates for $\theta\ne0$.

At $\theta=0$ take all first-layer variables zero and $g=1$.
The first layer is then zero, the pure and third rows give (1),
and any fixed second layer can be matched by (11). In the order
first, pure and third, second the Jacobian is block triangular.
The outer blocks are (11). In the middle block pure elimination
has constant nonzero pivots, the leading third row has pivot 3
in $g$, and the remaining determinant is $J_0$ up to a nonzero
constant. Thus for $J_0J_1\ne0$ the implicit function theorem
gives regular real solutions for sufficiently small nonzero
$\theta$ and all sufficiently small perturbations of these
normalized outputs.

To see the product count, denote physical coefficients by subscripts
in brackets. The degree-seven relation is
$$
 M_{[7]}=D_{[3]}+D_{[6]}M_{[9]}+D_{[5]}M_{[10]}-2D_{[6]}D_{[5]}.
$$
The pivot for the fourth product divided by $\theta^3$ equals
$g+4A_1A_2-3(A_1B_2+A_2B_1)+2B_1B_2$ and tends to one.
These identities are checked by expansion. The first two products
give $X^2,X^4$. Obtain $D$ by multiplying the two quartics
$$
 X^4+(D_{[6]}/2\pm1)X^2+
       (D_{[5]}/2\pm(D_{[6]}D_{[5]}/4-D_{[3]}/2))X
$$
and adding free readout. The triangular inverse in
[J14 §2](../degree32/function-field-abc/J14/README.md) then gives
$M$ with one product using just the fourth-product pivot.
In B form $D(M-N)$, add $V$ and multiply by $M+N$. In C form
$(M-N)(M+N)$, add $\alpha D+V$ and multiply by $D$.
Linear readout supplies the rest. The constant normalization
of $N$ in C may be changed as in §1. This reconstruction uses
no division by $q$ or $D_{[5]}$. It gives genuine six-product
programs with full coefficient rank.

## 4. A strict gap and its degree-17 endpoint

Set all $y_i,p,w,h,j$ to zero and $m=1$. Positive $m$ reduces
to this case by the weights of §3, replacing $k$ by $k/m^3$.
Write $x=d^2\ge4/3$. Then
$$
 \begin{aligned}
 \Delta&=x(7x^2-20x+16)/16,\qquad S=(x-1)^2/2,\\
 \Phi&=-x(19x^2-20x+4),\qquad
 K=(31x^3-96x^2+90x-16)/216 .
 \end{aligned}
$$
Here $\Phi<0,\Delta>0,S>0$ even at the turns. Put
$u=2|q/d|$, $0<u<\sqrt3$, so $x=4/(3-u^2)$. The narrower test
in (7) comes from $q/d>0$. Define
$$
 \begin{aligned}
 H_*&=1-u^2+u^4,\\
 A&=(2u^6+27u^4-24u^2+23)/(27(3-u^2)^3),\\
 B&=(27-50u+54u^2-28u^3+27u^4-2u^5)/(27u(3-u^2)^3).
 \end{aligned}
$$
The interval in (7) is
$A-B\sqrt{H_*}<k<A+B\sqrt{H_*}$.
Both $A,B$ and $(H_*B^2-A^2)/(u-1)^4$ after cancellation
are strictly positive, by the zero counts in the replay.
Hence the lower endpoint has maximum zero only at 1, with
order-four contact.

Put $M_*=H_*B'+H_*'B/2$. The polynomial
$$
 P_*=9u^4(3-u^2)^8(M_*^2-H_*(A')^2)/(u-1)^3
$$
is irreducible of degree 17 and has just one root in $(0,2)$.
It is in
$(0.5562729889175357021395264,0.5562729889175357021395265)$.
The replay certifies $A'>0$ and $M_*<0$ at this root $u_*$.
Thus the upper endpoint has a simple stationary point there,
and the lower endpoint has none there. At 1 the upper derivative
is $2A'(1)>0$. Since the upper endpoint tends to positive
infinity at both ends, its unique minimum is
$$
                  \kappa=(A-BM_*/A')(u_*).
$$
Reduction of this expression modulo $P_*$ gives a polynomial
of degree 16, so the value is nonrational. Its field degree
is 17 since 17 is prime. Rational sign checks at the isolated
root give the two bounds in the introduction. Both extrema
are attained. This proves the strict gap, including $k=1/32$.
For each fixed point of the gap, the scaled tests at infinity
are uniformly strict on a sufficiently small compact label
neighborhood. At both turns $S,\Delta$ stay strictly positive
and $|q(K-k)|$ tends to zero, with $\Phi$ strictly negative.
On the intervening compact arcs the strict inequalities persist
by continuity. This proves openness in all labels.

For $k<0$ choose the lower endpoint with $0<u<1$, and for
$k>\kappa$ the upper endpoint with $0<u<u_*$. In both cases
the endpoint varies with nonzero derivative there, and either
sign of $d$ works with $q/d>0$. The conic parametrization is
regular, $Lq\ne0$, and $F_b=\pm\sqrt\Delta\ne0$. After these
eliminations the last equation is $q$ times an endpoint minus
$qk$, so $J_0\ne0$. For $J_1$ scale to $d=1$ by the weighted
homogeneity, allowing a signed scale. Then
$$
 q=u/2,\quad e=(7+u^2)/12,\quad F_b=\pm\sqrt{H_*}/4.
$$
Solve the latter for $b$ and use $U_2=0$ for $c$. The norm
of $u^2J_1$ over the two radical signs is $(u-1)^8$ times a
degree-18 polynomial with no roots in $(0,1)$, verified by
the replay. This gives the two asserted regular lifts. At the
two endpoint values $0,\kappa$ the narrower branch has contact
orders four and two respectively and the other branch is wider.
No regularity at these endpoint contacts is asserted.

## 5. The split conic can give a half-open gap

Take zero $y_i,p,m,w,j$ and $h=3$. The normalization for
general $h>0$ follows again from the weights. With $x=d^2>0$
one has
$$
 \Delta=x(9+7x^2/16),\quad \Phi=-x(36+19x^2),\quad S=(3+x^2)/2 .
$$
The exterior interval has center and half-width
$$
 K=x(9/4+31x^2/216),\qquad
 R=\sqrt{9+7x^2/16}\big((3+x^2)/\sqrt3-(19x^2+36)/54\big).
$$
The upper endpoint increases strictly from $3\sqrt3-2$.
The lower endpoint stays below 2 since $R^2-(K-2)^2>0$.
To verify this last inequality, expand the expression as a
polynomial in $x$ and replace $\sqrt3$ by $1733/1000$ in the
negative radical term. The resulting lower bound is positive
at zero and has no positive roots. At $x=3$ one has $K-R>-2$.
At the vertex, $\delta=1$ and $K(0)=0$, so the C contribution
covers $[-2,2]$. The vertex and exterior tests now leave
precisely $2<k\le 3\sqrt3-2$. The right endpoint is included
because the infimum of $K+R$ on $x>0$ is never attained.

## Replay

The [independent elimination](quartic_windows32_audit.py) constructs
the B equations with $d$ free by symbolic monic division, solves
the C equations separately, and computes the two successive
resultants in $b,q$ before centering. In §4 use $x=d^2$. The norm
has a fixed factor $x^3$ outside the permitted region. Removing it
leaves a polynomial of degree 14 in $x$ whose discriminant in $x$
has a **single irreducible factor of degree 17** in $k$. The
upper contact at $u_*$ must annihilate this discriminant. Indeed
$d^2=4/(3-u^2)$ has nonzero derivative there, $q\ne0$, and the
corresponding equation in (5) has contact of order two. Since
$\kappa$ has degree 17, this factor is its minimal polynomial up
to a scalar. Its only root in the stated rational interval is
also checked directly. At $k=0$ the independent norm has a
fourfold zero at $x=2$. For §5 the replay retains $e$ at the
vertex and recomputes the circle and the cubic without dividing
by $L$.

Use Python 3.12, python-flint 0.9 and SymPy 1.14 with assertions
enabled. Run `python -B quartic_windows32.py` for the identities,
determinants, real root counts and sample tests. The
[transcript](quartic-windows32-replay.txt) also includes the independent run of `python -B quartic_windows32_audit.py`.
The optional argument `--labels FILE` reads the JSON array
$[p,m,w,h,j,k,y_2,y_3,y_4,y_5,y_6]$, with integers or quoted
rational numbers, and decides existence in either limiting system.
This is a classical proof with exact symbolic checks.

# A single equation through row nineteen in the real closure at 56

Use history 48, the triangular coordinates of [TWO-MINORS-56](TWO-MINORS-56.md),
and the genuine upper products of [TWIN-X](TWIN-X.md). In particular
$$
 T=[N^{1/4}]_+,\quad S=[\sqrt T]_+,\quad A=T-S^2,\qquad
 W=[\sqrt N]_+,\quad B=W-T^2,\quad C=[(N-W^2)/(2T)]_+ .
$$
Use
$$
 (a,b)=(A_6,A_5),\quad (p,q)=(B_{13},B_{12}),\quad
 (c,d)=(C_{13},C_{12}),\quad
             (v,w)=((C\bmod S)_6,(C\bmod S)_5-3ac/4).
$$

**Theorem.** Suppose $pc\ne0$ and put $m=2(q/p-d/c)$.
It suffices for the full real same-degree closure that
$$
 \begin{split}
      2(qc-pd)(pw-qv)-p^2 c(ad-bc)&=0,\\
                (3ac+2mv)^2+8mpc^2&\ge0 .                          \tag{1}
 \end{split}
$$
All coefficients outside the eight indicated triangular
entries are free. In particular this covers $N+\Pi_{18}$.
The case $m=0$ is allowed. Some extensions to $pc=0$
are given below. This is a sufficient test, with no converse
for the union of all physical programs.

The point of using **one** joint limit is as follows.
The moving space tends to
$\Pi_3+\langle X^5-r_0 X^4,M,T\rangle$.
The fifth-degree readout replaces the fourth and removes the
first determinant of TWO-MINORS-56. A constraint on the
fourth coefficient is absorbed by $r_0$. The two square
corrections will include multiples of order $e^{-4}$ of the
same monic seven, on a quartic-slope scale $t=1/e$.
They cannot be treated as two arbitrary corrections in an
already closed space. Four real arcs of the common prefix
solve the resulting ratio problem for **every** prescribed
pair of signed leading corrections.

## 1. Algebra at the limiting plane

Work first with $a p c m(ad-bc)\ne0$ and strict inequality.
Write
$$
 \begin{gathered}
  n=m d/c,\quad r=m/a,\quad u=n-rb\ne0,\qquad
  k=p/(2m),\quad \theta=-c/m,\quad
  \xi=(3\theta a/2-v)/(2m),\\
  M=S+r A+U,\quad U=u X^5+U_4 X^4+\cdots+U_0,\qquad Z=S-1/(2r).
 \end{gathered}                                                     \tag{2}
$$
Set $L_0=X^5-r_0X^4$ with $r_0=-U_4/u$ after $U_4$
has been found. Thus $U\in\Pi_3+\mathbb R L_0$. One has
$$
  Z^2=T-M/r+D,\qquad D=U/r+1/(4r^2),\qquad
        f=B-k(M^2-T)\in\Pi_{11}.                                   \tag{3}
$$
Indeed the two leading entries of $M^2-T$ are
$2m,2n+m^2=2m q/p$.

Choose $U_4,\ldots,U_1,z$ so that
$$
        \theta(T-ZM)-\xi[ZM^2/T]_+-zZ-C\in\Pi_4 .                  \tag{4}
$$
Set $U_0=0$. The top two equations are
$-\theta(m,n)=(c,d)$. In computing the two remainder
rows modulo $S$, use
$$
  T-ZM=3A/2-rSA+S/(2r)-SU+U/(2r)
$$
and note that the quotient $[ZM^2/T]_+$ has entries
$1,2m,S_5+2n+m^2$ at $7,6,5$. The two equations are
$$
  v=3\theta a/2-2m\xi,\qquad
         w+3ac/4=\theta(b+ad/(2c))-(2n+m^2)\xi .
$$
The first holds by definition and the second is
$m(pw-qv)=p(ad-bc)$, exactly (1).
Now divide the current left hand side of (4), initially with
$U=uX^5,z=0$, by $S$. Its quotient has degree at most four.
Take $z$ to be the constant of the quotient and the remaining
terms divided by $\theta$ to be $U_4X^4+\cdots+U_1X$.
This kills the quotient without affecting the two remainder
rows. In particular changes to $[ZM^2/T]_+$ from this last
step have cap four.

Set
$$
 \begin{gathered}
     J_0=\theta TM+\xi M^2+zT,\qquad
       E=N-(W+\theta)^2+2ZJ_0,\\
                g_*=[-E/(2Z)]_+,\qquad h=E+2Zg_* .
 \end{gathered}
$$
By (4) the quotient of $E$ by $2T$ has cap four, so
$E\in\Pi_{18},g_*\in\Pi_{11},h\in\Pi_6$. The two distinct
real roots $a_i$ of
$$
                       x^2-2(\xi/\theta)x-k=0
$$
exist precisely by the strict sign condition in (1).
They are nonzero. Put $t_i=2a_i/\theta$ and
$\chi_i=f_{11}/t_i+(g_*)_{11}$. We first assume these
last two numbers do not both vanish. Otherwise perturb
$N$ by $-2Z\varepsilon X^{11}$ at the very end. This only
changes $g_*$ to $g_*+\varepsilon X^{11}$ and does not
change (1)–(4).

## 2. What must be realized on one moving flag

We seek a positive constant $\lambda$ and a sign of $e$
with
$$
                    L^2=\lambda/e^4,\qquad L>0 .
$$
The superscript 2 on this scalar is essential. Let the true
four-gate basis be $\Pi_2,Q_e,L_e,M_e$ with
$$
 \begin{split}
 Q_e&=X^3+eX^4,\qquad L_e=L_0+P eX^6+2o e^2X^7+o e^3X^8,\\
 M_e&=M+\alpha eX^8+\beta e^2X^9-\beta e^3 X^{10}.
 \end{split}                                                       \tag{5}
$$
The four bounded shape entries $P,o,\alpha,\beta$ are
allowed to vary analytically. Lift $D$ to $D_e$ by replacing
$L_0,X^3$ by $L_e,Q_e$ in its expansion. Prescribe the
fifth element to be the monic centered fourteen
$$
                T_e=T+(M_e-M)/r-(D_e-D)+h/L^2 .                    \tag{6}
$$
It depends on the moving shape. This small change makes the
entire large final correction exact, since
$T_e-M_e/r+D_e=Z^2+h/L^2$.

The two further products, up to earlier readouts, must give
$$
   P_{i,e}=(T_e+a_i M_e)^2+f+\theta+t_i(L^2Z+g_*)+o(1),
                                 \qquad i=1,2 .                   \tag{7}
$$
Here the error is coefficientwise and need only be $o(1)$.
Indeed modulo these errors the right hand sides are
$$
  P_*+kT_e+t_i(L J_*-zT_e),
  \quad P_*=T_e^2+k(M_e^2-T_e)+f+\theta,\quad
  J_*=LZ+\frac{\theta T_eM_e+\xi M_e^2+zT_e+g_*}{L}.
$$
Take the two distinct-position linear combinations giving
$P_*+o(1)$ and $J_*+o(1)/L$ by the intercept and slope
in $t_i$, followed by the displayed old corrections. Each
sum and difference remains monic centered of degree 28.
Their product plus $L^2(T_e-M_e/r+D_e)$ tends to
$$
               (W+\theta)^2-2Z(J_0+g_*)+h=N .
$$
Indeed $P_*$ remains bounded and $J_*=O(L)$, so both
errors after multiplication vanish. This explains why
row 11 in the next solve can be met at the limit alone.

## 3. The common angular equations

Scale $y=eX$ and use hats with nominal degrees $3,5,7,14$
on $Q_e,L_e,M_e,T_e$. Put
$$
 \gamma=P/o,\quad \delta=1/o,\quad \rho=r_0e,\qquad
           \widehat C=y^8+2y^7+\gamma y^6+\delta y^5+\rho\delta y^3 .
$$
Use (9) and (10) of TWIN-X with $p$ there replaced by $P$,
$R$ replaced by $T_e$ and with the indicated $\rho$.
For clarity we derive the limiting conditions explicitly.
At zero the fourth product gives
$$
  z_0=6/(1+2P),\quad
  U=\gamma-6+z_0,\quad V=\delta-3\gamma+2z_0,\quad
           \alpha=U/V,\quad \beta=-1/V .
$$
Here $U,V$ are names for scalars confined to this section.
For the fifth product take the strictly positive quotient
of $(\widehat T_e-n_0\widehat C)/(y^4+y^3+l y^2+m_0 y+b_0)$.
With entries $Y_j$ of that quotient the first four
conditions at zero are
$$
 Y_7=V+2(Y_8-U),\quad Y_6=\gamma(Y_8-U),\quad
                     Y_5=\delta(Y_8-U),\quad Y_4=Y_3 .
$$
In addition the remainder entries 4 and 3 must agree.
Eliminating the fourth and fifth products gives the cubic
$$
 \begin{aligned}
   J(P,\gamma)={}&(16P^2+2P-3)\gamma^3+
        (-160P^2+16P+6)\gamma^2\\
       &+(384P^2+32P-11)\gamma-256P^2-128P=0 .                     \tag{8}
 \end{aligned}
$$
More precisely solve the first two for $m_0,b_0$. The third
becomes a quadratic in $l$ with leading coefficient 7 and
discriminant
$$
    88\gamma^2-52\delta\gamma+\delta^2-420\gamma+112\delta+1176.
$$
The fourth reduced modulo this quadratic is
$-J/(P(2P+1))$. The cubic coefficient of the remainder
of $\widehat C$ by the divisor, less that same quadratic,
is affine in $l$ with slope $-4\gamma-2\delta$.
This is the last pivot in $n_0$ up to sign at the roots.
The identities are verified in [h7_arcs.py](h7_arcs.py). At all points used
below $P\gamma(1+2P)V\ne0$, $J_P\ne0$ and the discriminant
is positive. Thus at least one choice of $l$ gives the
needed pivot. With $\gamma$ fixed the full ordinary
implicit solves exist analytically in $e$ near each such
point. The dependence of (6) on the data causes no
coupling in the derivative at zero, where $\widehat T_e=y^{14}$
independently of them. This provides (5),(6) using the
true first five products on either sign of $e\ne0$.

## 4. The two escaping squares on this same prefix

In the scaled basis reduce by $\widehat T_e,\widehat M,\widehat L,
\widehat Q,y^2,y,1$ at rows $14,7,5,3,2,1,0$. Denote a
nonpivot entry of the reduction by brackets and a subscript.
At zero the pivot matrix is triangular with diagonal one.
Define, independently for each of the positions,
$$
 D_i=y+x_i y^2+v_i\widehat Q+l_i\widehat L+k_i\widehat M,
 \qquad \mu_i=-f-\theta-t_i(L^2 Z+g_*).
$$
Solve
$$
        w_i[D_i^2]_j=[e^{11}\mu_i(y/e)]_j,
              \quad j=4,6,8,9,10.                                  \tag{9}
$$
These five equations have five unknowns $x_i,v_i,l_i,k_i,w_i$.
Both sides are analytic including at zero because
$e^{11}L^2Z(y/e)=\lambda e^7Z(y/e)$. Require equality also
at row 11 **at zero**. Before reduction the right hand side
at zero is
$$
               A_i y^7+B_i y^{11},\qquad
                  A_i=-t_i\lambda,\quad B_i=-t_i\chi_i .
$$
Reduction removes the seventh entry with
$y^7+\alpha y^8+\beta y^9-\beta y^{10}$. In particular
the right hand side of (9) need not vanish.

Omit subscript $i$ temporarily and put
$\eta=A_i/(2w_i)$. At zero set
$$
 \begin{aligned}
 v&=x-x^2/2,\qquad V_*=v(1+x),\qquad
 l=P V_*-xv-v^2/2,\\
 R_*&=(P+x)l+v^2-2o V_*,\\
 \Phi&=(2o+Px+v)l+v^2/2-o V_*,\\
 \Psi&=(o+2ox+vP+v)l,\quad
       \Omega=(ox+2ov+vP)l+l^2/2 .
 \end{aligned}
$$
The first two assignments solve rows 4 and 6. The last
three rows of (9), after division by $2w_i$, are exactly
$$
 k_i+\Phi=\alpha(R_*-\eta),\quad
 (\alpha+x)k_i+\Psi=\beta(R_*-\eta),\quad
 (\beta+\alpha x+v)k_i+\Omega=-\beta(R_*-\eta).
$$
Thus put
$$
 \begin{gathered}
 c_*=\beta-\alpha(\alpha+x),\qquad n_*=\alpha\Psi-\beta\Phi,\\
 H(x)=\{c_*(\Psi+\Omega)+(\alpha+\beta+x(1+\alpha)+v)n_*\}/v,\\
          k_i=n_*/c_*,\qquad \eta=R_*-(k_i+\Phi)/\alpha .
 \end{gathered}                                                     \tag{10}
$$
Here $H$ is a seventh-degree polynomial. It suffices that
$H(x)=0$ simply with $v c_*\alpha\eta\ne0$. Then (9)
has invertible derivative by these eliminations. The
eleventh row requires
$$
      \chi_i=\lambda r_i,\qquad
 r_i=\frac{(x-1)\beta k_i+v(\alpha k_i+o l)+v(k_i+2o l)+P l^2}
              {\eta}.                                               \tag{11}
$$
Indeed the numerator is the eleventh entry of the square
divided by two.

Order the two positions so that $|\chi_1|\le|\chi_2|$
and $\chi_2\ne0$. Section 5 provides a point on (8)
and two such simple roots with
$$
   r_1/r_2=\chi_1/\chi_2,\qquad
       \operatorname{sgn} r_2=\operatorname{sgn}\chi_2,\qquad
       \operatorname{sgn}(\eta_1\eta_2)=\operatorname{sgn}(t_1t_2).
$$
Set $\lambda=\chi_2/r_2>0$ and $w_i=-t_i\lambda/(2\eta_i)$.
Now $w_1,w_2$ are nonzero with the same sign. Solve (9)
by the implicit function theorem on the moving prefix.
No derivative of the ratio in (11) is required.

Use $e$ of the common sign and take the two actual products
$$
 (T_e+a_i M_e+Z_i)(T_e+a_i M_e-Z_i),
       \qquad Z_i=\sqrt{w_i/e^9}\ e^{-1} D_i(eX).
$$
These operands are genuine elements of the fifth space.
After old corrections the difference from (7) is zero in
rows below 11 by (9), is $o(1)$ at 11 by (11), and has
size $O(e^{j-11})$ in each row $j=12,\ldots,20$ by
boundedness of the scaled reduced difference. This follows
by rescaling the full reduction of
$w_iD_i^2-e^{11}\mu_i(y/e)$, so no higher term is discarded.
This proves (7) with the required errors and completes
the construction.


## 5. All ratios on four short real arcs

Use [h7_twin.py](h7_twin.py) with python-flint, assertions enabled.
It works at 160 bits throughout. For each interval in $\gamma$
take the indicated branch of (8), and on it the indicated
simple roots of (10). The initial approximations in the file
are proposals only. The intervals are given in units of
$10^{-4}$. The signs in order are those of $r_2,\eta_1\eta_2$.
Each pair of endpoint values shown has error less than
$0.0001$ in each entry.

| $\gamma$ interval | signs | $r_1/r_2$ at the two ends |
|---|---|---|
| $17455,17525$ | $+,+$ | $-1.11719,\quad 1.00086$ |
| same, different second root | $-,-$ | $2.51766,\quad-2.15583$ |
| $35105,35135$ | $-,+$ | $1.12070,\quad-1.03123$ |
| $34900,35015$ | $+,-$ | $0.00294,\quad-1.06730$ |
| $20485,20630$ | $+,-$ | $1.05962,\quad-0.00228$ |

For each sign pair the continuous ranges include $[-1,1]$.
Here is the verification of continuity and all guards.
On a subinterval centered at $\gamma_0$ with radius $r$
use a trial midpoint $P_0$. On an interval about $P_0$
compute the upper bound
$$
       d=\frac{|J(P_0,\gamma_0)|+\sup|J_\gamma|r}
                        {\inf|J_P|}.
$$
The derivative denominator stays positive in absolute value
and $d$ is strictly less than the trial radius. Thus the
equation has one simple root on the trial interval above
every $\gamma$, within distance $d$ of $P_0$. The same
test for $H$ uses $P'=-J_\gamma/J_P$ in its total partial
derivative at fixed trial $x$. The derivative in $x$ is
bounded away from zero on the entire trial rectangle.
First-order power series give the two derivative bounds by
the chain rule. In (10) the implementation divides all of
$l,\Phi,\Psi,\Omega,k_i$ by $v$ before substitution, and
restores that factor in $\eta_i$. It checks $vc_*\alpha\eta_i$
nonzero for each selected root, $r_2\ne0$, the prefix
denominators and the strict quadratic discriminant.

The four intervals use $32,4,128,128$ subintervals respectively.
At every subdivision point repeat the certification at that
single value. The enclosed first-stage roots agree by the
derivative test on the union of overlapping enclosures.
For each selected $x$ the point enclosure is in both of
the incident trial intervals. These checks certify the same
analytic branches through all subdivision points. The script
tests the endpoint inequalities and the eight required
signed half-intervals directly.

## 6. Closure and some singular data

For $pc\ne0$, $m\ne0$ use $a,b,p,q,c,d,v$ as coordinates,
solving (1) for $w$. Increase the absolute value of
$3ac+2mv$ if necessary to make the inequality strict, then
perturb off $a(ad-bc)=0$. When $m=0$ the equation forces
$ad=bc$. Perturb $d$ to give $mp>0$ and solve the equality
for $b$, keeping $w$ fixed. These limits prove the stated
result. All perturbations lift by the independent triangular
output coordinates of TWO-MINORS-56.

There are further sufficient cases with the same equality.

* For $c=0,\ p d\ne0$, the equality forces $pw=qv$.
  Perturb $v$ to be nonzero, changing $w$ along with it,
  then take $c$ small nonzero and solve for $w$. The
  inequality holds strictly by $|m|\to\infty$.
* For $c=d=0,\ p\ne0$, first take general $a,b,v,w$
  with $pw-qv\ne0$. For small $c\ne0$ solve
  $d=cL$, $2(q-pL)(pw-qv)=p^2 c(aL-b)$, so $L\to q/p$.
  Then $m/c$ has a finite limit and the discriminant
  divided by $c^2$ tends to
  $(3a+2p v(aq/p-b)/(pw-qv))^2>0$ for these general
  choices. Take closure again.
* For $p=c=0$ perturb the other data first so $qdva\ne0$.
  With $p$ small nonzero solve (1) for $c$ near zero by
  its nonzero derivative $-2q^2v$. Thus $c/p\to d/q$,
  $m\sim-pad/(qv)$ and $3ac+2mv\sim pad/q$. The other
  term in the discriminant is $O(p^4)$, so it is positive
  for small nonzero $p$.
* For $p=0,\ c q\ne0$ the equality forces $v=0$.
  A sufficient additional condition is
  $(3ac+4w)^2+16qc^2\ge0$. Indeed under strict inequality
  take small nonzero $p$ and solve for $v$ in (1).
  Then $v/p\to w/q$, giving exactly the displayed
  discriminant limit. Equality follows by moving $w$.
* For $p=q=0,\ c\ne0$ a sufficient condition is
  $(w-dv/c)^2-2v(ad-bc)\ge0$. Under strict inequality
  and generic other data solve
  $2(t-d/c)(w-tv)=ad-bc$ over the reals.
  Put $q=pt$ and let $p\to0$ through values with $mp>0$.
  This proves the assertion. Equality is obtained by
  varying $w$, then perturbing to generic data.

## 7. The excluded line on the next two coordinates

Take fixed entries through degree 21 with $pc\ne0$ and
$m=2(q/p-d/c)\ne0$. In the $(v,w)$ plane of (1) all points of
$$
                   w=(q/p)v+(ad-bc)/m                              \tag{12}
$$
are covered for $mp>0$. For $mp<0$ the same holds outside
the open interval of $v$ centered at $-3ac/(2m)$ of radius
$|c|\sqrt{-2mp}/|m|$. The two endpoints are covered as
well. Indeed the first equation of (1) is exactly (12) and
the second equation is the indicated interval test.
At fixed upper entries $v,w$ are independently variable
with $N_{20},N_{19}$, each with derivative $1/2$ in its
own entry and zero cross-derivative. This follows by
monic division by $2T$ and then by $S$, both centered.
In particular one does not need $ad-bc=0$ to fill all
lower coefficients there. Formula (12) uses the subtracted
$w$ from this note. In [ONE-MINOR-56](ONE-MINOR-56.md) the
unsubtracted entry has the same letter.

A cross-check on the normalization is useful. Subtract
$(q/p)v$ from the equation for $w$ in §1. Since
$q/p=d/c+m/2$, the result is
$w-(q/p)v=\theta(b-ad/c)=(ad-bc)/m$.
The [run log](h7-twin-replay.txt) checks both the symbolic
prefix reduction and the four ranges of real shape data.
These checks do not assert global nonoverlap of the
projected gaps at arbitrary high data.

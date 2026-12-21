# Complementary fifth-product gaps over one degree-56 target

Work with the centered monic real model and history 55 in
[the full classification](EIGHT-FLAGS.md). A **terminal datum** here
is a candidate for the last product. It includes its two actual
monic polynomial operands. The operands need not yet be generated.
Write $\Pi_i$ for polynomials of degree at most $i$.

**Theorem.** At every general degree-56 target, for every sufficiently
large $K>0$, two real terminal data suffice for **every prescribed real
quartic slope** $t$. They meet the exact last-product equation with the
same target and the same leading square $K$ of the half-difference.
For each datum and slope there is a specified four-product space
$V_t$ with pivots $0,1,2,4,6,7$. Its monic quartic is $X^4+tX^3$
modulo $\Pi_2$. For at least one of the two data there is a regular
real fifth product adjoining the canonical fourteen
$H=[N^{1/4}]_+$ to $V_t$. All coefficients of $N$ are kept fixed.
The final readout after absorbing the basis of the last two
new directions belongs to $V_t+\mathbb R H$.

In fact each datum separately has **exactly one open interval**
of slopes admitting no such fifth product. On its complement a real
fifth product exists, regular away from the two endpoints. These
intervals escape with opposite signs and magnitude comparable to
$K^{1/10}$. The bound concerns the whole line, including slopes
depending arbitrarily on $K$. Even a negative discriminant in the
middle of such an interval is compatible with a regular fifth
product at the **same** slope on the other terminal datum.

Section 4 strengthens this to arbitrarily many choices with
pairwise disjoint exclusions.

The two products still to be verified are the two real positions
on a single pencil, as in [the two-position construction](DOUBLE-CROSSING.md).
In particular taking one position from each datum is not justified.
This is a result on an intermediate projection, not an open gap
in the sense of [typical costs](TYPICAL-COST.md).

## 1. Exact fifth-product equation

Take any centered monic fourteen $H$, monic six $C_0$ and centered
monic seven $T_0$. Let
$$
 Q=X^4+tX^3,\qquad V_t=\langle 1,X,X^2,Q,C_0,T_0\rangle.
$$
This space is attainable for every choice, by
[the first four products](QUARTIC-56.md#1-a-real-chart-with-movable-quartic).
Reduce the six and seven by the quartic and $\Pi_2$, giving
$$
 C=X^6+aX^5+bX^3,\qquad T=X^7+cX^5+dX^3,\qquad
 b=(C_0)_3-t(C_0)_4,\quad d=(T_0)_3-t(T_0)_4.
$$
A monic fourteen can only come from two sevens. Make both monic
and drop their constants modulo $V_t$. The mean has zero sixth
coefficient by centering. For
$$
 U=T+rQ+uX^2+(v+w y)X,\qquad Z=w C+lQ+yX^2+zX,
 \qquad F=U^2-Z^2-H
$$
we seek $F\in V_t$. The twelfth row requires $w^2=2c-H_{12}$.
A negative value is impossible. We treat the strictly positive case,
where either choice of sign just orders the two factors.
All remaining rows above seven force
$$
\begin{aligned}
 r&=H_{11}/2+a w^2,\qquad D=d+rt,\qquad
 l=(2D+c^2-a^2 w^2-H_{10})/(2w),\qquad B=wb+lt,\\
 u&=H_9/2-cr+w B+a w l,\qquad
 v=H_8/2-cD-r^2/2+a w B+l^2/2.
\end{aligned}                                                       \tag{1}
$$
Only the following two equations remain. The nonzero divisor $h$
is arbitrary at this stage.
$$
\begin{aligned}
 (F_5-cF_7-aF_6)/h&=A_0+A_1 y+A_2 z=0,\\
 F_3-tF_4-dF_7-bF_6&=B_0+B_1 y+B_2 z+t y^2-2yz=0 .
\end{aligned}                                                       \tag{2}
$$
Explicitly,
$$
\begin{aligned}
 h A_1&=2(wr+a l-B), &h A_2&=2(w(c+a^2)-l),\\
 B_1&=2w(u-tD+ad-bc)+2b l, &B_2&=2(tB+dw+ab w).
\end{aligned}                                                       \tag{3}
$$
For $A_0,B_0$ simply use $y=z=0$.
The binary intersection discriminant is
$$
 \mathfrak D=(2A_0+A_2 B_1-A_1 B_2)^2
       -4(t A_2+2A_1)(A_2 B_0-A_0 B_2).                            \tag{4}
$$
If $A_2\ne0$ this is the discriminant after eliminating $z$ and
multiplying by $A_2$. A positive value gives a finite simple real
solution even if the quadratic drops to a linear equation. A
negative value excludes every real solution. When $A_2=0\ne A_1$
the first equation fixes $y$ and (4) is the square of
$A_1(B_2-2y)$. Again strict positivity suffices. A simple solution
gives a regular original product equation by the successive
eliminations. We handle zeros of (4) below where both $A_2$ and
$t A_2+2 A_1$ are nonzero.

## 2. Moving the whole slope line

The following calculation does not use the terminal equations.
Let $R$ be a centered monic seven and
$A=H-R^2\in\Pi_6$, with $A_6\ne0$. Take real analytic families
$$
 C_0=A/A_6+h\eta+O(h^2),\qquad T_0=R+h^2\tau+O(h^3),\qquad
 \eta,\tau\in\Pi_5.
$$
Assume
$$
 \tau_5>0,\qquad d_*:=A_6\eta_5\ne0,\qquad
 \mu:=\frac{2(A_5/A_6)\tau_5-\tau_4}{\sqrt{2\tau_5}}\ne0.             \tag{5}
$$
Choose $w=h(\sqrt{2\tau_5}+O(h))$ analytically on the two sides.
Then $r=R_4+O(h^2)$ and $D=R_3+O(h^2)$ coefficientwise as a
polynomial in $t$. In particular
$$
                  l/h=\lambda+\mu t+O(h),
$$
where $\lambda$ depends on $\tau_3,\tau_5,R_5,A_5/A_6$ only.
Use (1) to get $u=R_2+O(h^2)$ and $v=R_1+O(h^2)$, again
coefficientwise. Thus $U$ at $y=z=0$ is $R-R_0+O(h^2)$.
The constant shift has no effect on the reduced rows to first
order, since $R-T_0=O(h^2)$. In (2), $A_0=d_*+O(h)$ and
$B_0=O(h)$. Indeed reducing $-A$ by $C_0$ leaves
$h A_6\eta+O(h^2)$.

Use one additional open condition. At $h=0$, the limiting
linear polynomial $A_2$ has one simple zero $t_0$ and we require
$A_1(t_0)\ne0$. By (3) this last restriction reads
$$
 R_4+\frac{A_5}{A_6}\Big(R_5+\frac{A_5^2}{A_6^2}\Big)
     -\frac{A_3-t_0 A_4}{A_6}
     -t_0\Big(R_5+\frac{A_5^2}{A_6^2}\Big)\ne0.                      \tag{6}
$$
Consequently $A_1,A_2$ have no common real zero for small $h$.
In fact the root of the linear polynomial stays bounded and simple.

Here is the uniform calculation at infinity. With degrees taken
in $t$, the following bounds are coefficientwise. In the last
column the remainder in parentheses has the specified degree
**or lower**.
$$
\begin{array}{c|c|l}
        &\deg_t&\text{expansion}\\\hline
 A_0&4&d_*+O(h)\\
 A_1&2&-2\mu t^2+(\deg\le1)+O(h)\\
 A_2&1&-2\mu t+(\deg\le0)+O(h)\\
 B_0&5& O(h)\\
 B_1&2& O(h)\\
 B_2&3& h(2\mu t^3+(\deg\le2)+O(h))
\end{array}
$$
The bounds in the middle column are upper bounds. For the constant
entries of (2), at $y=z=0$ the degrees of $F_7,F_6,F_5,F_4,F_3$
are at most $3,4,3,4,4$, respectively, by (1). In addition
the order-$h$ coefficient of $B_0$ has degree at most one by
the reduction of $-A$ above. This last bound matters in (4).

Put $h=\rho^5,\ t=x/\rho$, with signed $\rho$. Substitution in
(4) gives a polynomial of degree at most ten in $x$ with analytic
coefficients at $\rho=0$ and limit
$$
 4\big(d_*^2-8d_*\mu^2 x^5+4\mu^4 x^{10}\big).                       \tag{7}
$$
Indeed $A_2 B_1$ tends to zero, $A_1 B_2$ tends to
$-4\mu^2 x^5$, and $(t A_2+2 A_1)A_2 B_0$ tends to zero.
The remaining nonsquare contribution is $-48d_*\mu^2 x^5$.
These are limits of polynomial coefficients, so there is no
restriction on the size of $t$ in the root count.

All ten complex roots of (7) are simple. Exactly two are real,
with
$$
             x_\pm^5=\frac{d_*}{\mu^2}\Big(1\pm\frac{\sqrt3}{2}\Big).
$$
For small nonzero $\rho$ the same root count holds, by the
implicit function theorem and the nonvanishing leading coefficient.
In the $t$ coordinate the two endpoints are
$x_\pm/\rho+O(1)$ and have sign $\operatorname{sgn}(d_* h)$.
There $A_2$ and $t A_2+2 A_1$ have respective leading terms
$-2\mu t$ and $-6\mu t^2$, so each endpoint has a finite real
double solution. Between them (4) is negative. Elsewhere it is
positive. By (2) this gives exactly the claimed forbidden
interval, including the exclusion of all alternative
factorizations in this space. The intervals for $h$ and $-h$
are disjoint.

## 3. Putting both ends over the identical target

Set $R=[N^{1/8}]_+$ and use §§2–3 of
[the terminal expansion](DOUBLE-CROSSING.md), with $Y_v$ replaced
by the entire fixed $N$ and all extra variations zero. All equations
here apply to a general centered monic $N$. Write
$$
 N=R^8+4AR^6+4B'R^5+\cdots,\qquad D'=[A^2/R]_+,\qquad
 B'=\beta_A A+r_*D'+\kappa X^4+\Pi_3.
$$
Indeed the first coefficient is the same $A=H-R^2$ as above.
The entries of $R,A,B'$ are free, with $R$ centered, and
$D'_5=A_6^2,\ D'_4=2A_6A_5$.

Use the [three-parameter terminal branch](TERMINAL-55.md), with
a fixed shape $(\ell,k)$ and both signs of $h$. Its monic factors
are $M\pm J/h$ of degree 28, with $J$ monic of degree 21, so
$K=h^{-2}$. The residual $N-M^2+KJ^2$ belongs to
$\langle H,C_h,A_h,1\rangle$ and $[J/H]_+=C_h+\ell/h$.
Use
$$
 C_0=A_h/(A_h)_6,\qquad T_0=R_h-(R_h)_6 C_0,\qquad R_h=C_h-h c_* A_h
$$
where $c_*$ is the transfer entry $j_2^2$ of DOUBLE-CROSSING.
This gives the required membership and leading data on
**every** slope. The transfer coefficients in (11) of that note give
$$
\begin{aligned}
 A_h&=A+h(b_B B'+b_D D')+O(h^2),\\
 R_h&=R+h^2(a_B B'+a_D D')+O(h^3),\\
 \eta_5&=A_6(r_* b_B+b_D),\quad
 \tau_5=A_6^2(r_* a_B+a_D),\quad
 2(A_5/A_6)\tau_5-\tau_4=-a_B\kappa .
\end{aligned}
$$
The shape can be chosen so $r_*a_B+a_D>0$, $a_B\ne0$ and
$r_*b_B+b_D\ne0$ by the shape test in TERMINAL-55. This gives (5)
since $\kappa\ne0$ generically. Condition (6) costs at most one
value of the free $R_4$, because $D'$ down to its cubic term
is independent of $R_4$ and so are $t_0$ and the three entries
$\tau_3,\tau_4,\tau_5$. Equivalently one can use the two shapes
near $k=-1,-1/4$ in that test and take the limit $\ell=0$
for (6), avoiding the two exceptional $R_4$ values before the
small nonzero shape perturbation. No denominator in $t_0$ uses
$\eta_5$. Thus all restrictions hold on a dense real algebraic
open set. Now §2 applies at both signs and proves the theorem.

The proof uses real analytic branches at a fixed general target,
with no truncation of the polynomial produced at finite $h$.
Only the choice of products six and seven is relaxed. In particular
the exclusion in one bounded interval refers to a specified
four-product space and $H$, not to all possible intermediate
spaces for that terminal factorization, and not to all histories.

## 4. Arbitrarily many competing fifth products, uniformly in slope

For any fixed integer $n\ge2$, at each sufficiently large common $K$
one can pick $n$ distinct terminal data, **before** the slope is
specified. For every $t$, at least $n-1$ of them have two distinct
regular real fifth products each, counted as unordered pairs of
monic inputs with constants dropped. All those choices persist on
open sets of the two terminal shape parameters at fixed $K$.
The target is general independently of $n$.

Indeed the only additional exclusions one must make for two such
products, besides a closed bad interval from §2, are the zeros
of $A_2$ or $t A_2+2 A_1$. We can make these finite exceptional
sets disjoint across all shapes and bounded as $h$ tends to zero.
Write
$$
 \alpha=A_5/A_6,\quad \beta=A_4/A_6,\quad \gamma=A_3/A_6,\quad
 \Delta=\beta-R_5-\alpha^2,\quad g=R_4-\gamma+\alpha\beta,\qquad
 t_*=(B'-\beta_A A-r_*D')_3/\kappa .
$$
Let $\phi=r_*a_B+a_D>0$ and $q=-a_B\kappa/(2A_6^2\phi)$.
As $D'_3=2A_6 A_4+A_5^2-R_5 A_6^2$, the limit of $l/w$ is
$\beta+q(t-t_*)$. By (3) the limits after division by $2w/h$ are
$$
 A_2:\ -\Delta-q(t-t_*),\qquad
 t A_2+2 A_1:\ 2g-t\Delta+(2\alpha-3t)q(t-t_*).                     \tag{8}
$$
Assume $\Delta\ne0$ and $2g\notin\{t_*\Delta,2\alpha\Delta/3\}$.
These are generic conditions, using $A_4$ and $R_4$ freely.
Neither polynomial has a root for all $q$. A common root of the
two satisfies $2g+2(t-\alpha)\Delta=0$, fixing $t$ and hence
excluding at most one $q$.

First put $\ell=0$. The Wronskian in [TERMINAL-55](TERMINAL-55.md)
shows that $q$ ranges over an open interval by varying negative $k$
with $\phi>0$. Choose the $n$ values in succession, avoiding the
finite exceptional sets already chosen and keeping both polynomials
at full degree. Also require $\partial_\ell(r_* b_B+b_D)\ne0$
at each shape, excluding only finitely many $k$. Perturb $\ell$
individually through sufficiently small nonzero values.
All the bounded-root separations persist, even for small nonzero
$h$, as the leading coefficients stay nonzero.

At each of the $n$ shapes $d_*/\mu^2$ varies through zero with
nonzero derivative in $\ell$. Prescribe small nonzero values of
that ratio with like signs and successive magnitudes in ratio 20.
This is greater than $(1+\sqrt3/2)/(1-\sqrt3/2)$.
The limiting intervals in the scaled coordinate of (7) then
have disjoint closures. This property persists at sufficiently
small common positive $h=K^{-1/2}$. They escape every bounded
set in the original slope coordinate. The distinct shapes give
distinct terminal data by the rescaled ordered limits. Away from
all exclusions for a particular shape, (2) has exactly two real
simple solutions, giving the assertion by the implicit function
theorem.

[Reproducible calculation](fifth_55.py) checks the triangular
rows, the linear and quadratic equations and the entire scaled
discriminant, with [replay](fifth-55-replay.txt).

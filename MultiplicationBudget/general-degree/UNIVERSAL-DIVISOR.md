# A single twelfth-degree divisor that works uniformly over the three budgets

Let $K_j=\overline{E_j}$ in [TYPICAL-COST](TYPICAL-COST.md).
These are the full real same-degree closures at 32, 44 and 56.
Write $\Pi_k=\mathbb R[X]_{\le k}$. Take the following **fixed**
real monic polynomial
$$
 \begin{split}
 1000D_*={}&1000X^{12}-131X^{10}+704X^9+928X^8+558X^7\\
 &+401X^6+410X^5+2305X^4+459X^3-3633X^2+3317X+2693 .
 \end{split}
$$
There is a neighborhood $\mathcal U$ of $D_*$ in the full monic
degree-12 space for which the following results hold. In particular
the two divisors can be taken **equal**, without any knowledge of
the input. The conclusions also apply with independently chosen
$D_1,D_2\in\mathcal U$. We use affinely equivalent representatives
$$
      P_{s,t}(X)=s^r P((X+t)/s)
$$
for monic $P$ of degree $r$ and $s>0$. These preserve the exact
minimum cost, as well as membership in any fixed budget's closure,
interior or gap. A positive dilation and a translation preserve the
connected component of the starting point in each of these sets.
Nonunit leading coefficients may first be divided out, and restored
by a common scaling of the target and the arbitrary remainders.

For finite programs there is also a [uniform regular
version](DIVISOR-SECTIONS.md). Using fixed rational shifts it
handles remainders up to a positive constant times the leading
coefficient after dilation. In (1) and (2) below the shifts may
depend on the source and **all remainders, without any bounds,**
are allowed for the closure assertions.

## 1. Main statements

**Two steps from 32.** For every monic $P$ of degree 32 and every
sufficiently small $s>0$, there are $t,u\in\mathbb R$ such that
$$
 \begin{aligned}
       Y&=D_1 P_{s,t}+R_1\in\operatorname{int}K_7,\\
       N&=D_2\,Y(X+u)+R_2\in K_8
 \end{aligned}                                                       \tag{1}
$$
for **all** $R_1\in\Pi_{14},\ R_2\in\Pi_{30}$ simultaneously.
In particular, with the usual two remainders of degree at most 11,
every pair of remainders is allowed. The middle translation can
be fixed before either is specified. In fact $t,u$ can be chosen
analytically in the coefficients, the divisors and $s$ near $s=0$.

**One step from 44.** For every monic $Q$ of degree 44 and every
sufficiently small $s>0$, some $v$ gives
$$
                 D_2 Q_{s,v}+R\in K_8
                           \qquad\text{for every }R\in\Pi_{30}.     \tag{2}
$$
Again $v$ is independent of $R$ and can be taken analytic locally.

**Two steps without a middle translation.** There is also a
version of (1) with $u=0$ which uses a change of the centered
quartic coefficient of the source. For a centered monic $P$ of
degree 32 and small $s>0$, some $t,b$ give (1) with $u=0$ and
$$
                  P_{s,t}\quad\text{replaced by}\quad
                  P_{s,t}+b(X+t)^4 .                              \tag{3}
$$
The functions $t,b$ can be taken analytic at $s=0$ and $b(0)\ne0$.
At general high coefficients $P_{30},\ldots,P_5$, if $P$ is in
$H_6$ this new representative is **also** in $H_6$. We make no
component claim for the quartic change. In this version the upper
target with ordinary remainders can be written as $D_2 D_1$ times
the new representative plus an **arbitrary** polynomial of degree
at most 23, by division by $D_2$.

There is no claim that the points in $K_8$ have a finite program at
the limiting coefficients. In (1) and (3), for a fixed pair of divisors
and for fixed small $s$, either small transverse change of $t$ or
$b$, respectively, gives a regular **actual** seven-product inverse
for the first lift, uniformly over a prescribed compact set of $R_1$.
The size of the change can depend on the compact set. This last
assertion concerns only the first lift.

## 2. Proof by two independent hyperplane conditions

Center each upper output of degree $n$ by replacing $X$ by
$X-Y_{n-1}/n$ for the appropriate monic output $Y$. This is a
free invertible change and preserves the degree bounds on remainders.

For the first step use the notation of
[LOG-CONE-44 §1](LOG-CONE-44.md), [LOG-MARK-44 §1](LOG-MARK-44.md)
and [LOG-PAIR-44 §§1–5](LOG-PAIR-44.md). Solve the two equations
$f_1=f_2=0$ followed by the three finite marking equations (3) of
LOG-MARK-44 in $(d,e,c,a,\lambda)$. Denote this list of five
functions by $M$. Require the Jacobian $M'$ in the five unknowns
invertible, the two vector rows of the marking invertible in
$a,\lambda$, and
$$
             h\Phi a_0\lambda\det(k,q)\ne0 .
$$
The remaining equation is the affine condition $\mathfrak l=0$
of LOG-PAIR-44. We check its actual derivative $\dot{\mathfrak l}$
on the marked family and both reciprocal position guards in §3
of that note. These checks replace every generality hypothesis
needed for its local two-sided assertion. In detail $M'$ invertible
implies the first two rows have rank two, the marked solution
is simple, and the analytic weak lift can be taken using
LOG-CONE-44 §6. The direct real solve (6)–(8) of LOG-PAIR-44
then gives a neighborhood in the closure and real regular inverses
off the plane. The plane, the three guards and all derivatives
used for this conclusion are independent of rows below 15.

For the second step use the notation of
[DOUBLE-CROSSING §10](DOUBLE-CROSSING.md). The variable $k$ here
is a scalar shape parameter, independent of the vector $k$ in
the previous test. We impose
$$
  r(k)=r,\qquad
  \sigma C-r\sigma E+u_B(k)\sigma D_B+u_D(k)\sigma D_D=0.            \tag{4}
$$
We check all the inequalities there strictly, with $0<k<1/10$.
This is the increasing inverse branch, since the derivative's
quartic is positive up through $1/10$. The inequality $r<1/3$
and the proof in that reference identify the required root.
The two equations and all its high guards are insensitive to
coefficients below 31. Indeed in the last equation the lowest
row is the cubic coefficient of $C$ obtained from the power $R^4$
of a degree-seven polynomial. Changes at degrees 30 and below
can affect $C$ only by an element of $\Pi_2$.

The limiting test polynomials at $s=0$ are therefore
$$
 \begin{array}{ll}
 Y_0=D_*(X)(X+t)^{32},&
 N_0=D_*(X)D_*(X+u)(X+t+u)^{32},\\
 N_1=D_*(X)(X+v)^{44},&
 N_2=D_*(X)^2(X+t)^{32},
 \end{array}                                                       \tag{5}
$$
with centering understood. The following three regular systems
are certified in [the arithmetic proof](DIVISOR-AUDIT.md).

* At $Y_0,N_0$ solve $M=0,\mathfrak l=0$ in the five marking
  unknowns and $t$, and (4) in $u,k$. The full Jacobian is block
  triangular. Its two diagonal blocks are nonsingular.
* At $N_1$ solve (4) in $v,k$, with invertible Jacobian.
* At $Y_0,N_2$ solve $M=0$ and (4) in the five marking unknowns
  and $t,k$. Here the second block is independent of the five
  unknowns. At this solution $t\ne0$ and the **unadjusted**
  $\mathfrak l$ is nonzero. The quartic term in (3) changes
  neither block. In the first lift it changes no row above 16,
  and in the second no row above 28. The extra row-16 entry is
  invisible to $\mathfrak l$, and the change of row 15 for unit
  $b$ is $-84t/11$ by [QUOTIENT-PLANES (1)](QUOTIENT-PLANES.md).
  Thus $b=11\mathfrak l/(84t)$ solves the last equation, with
  nonzero derivative. For moving divisors and lower polynomials
  this last pivot stays nonzero by continuity. The derivative
  and guards of the true marked family are checked **after**
  inserting this quartic.

Now $P_{s,t}$ is polynomial in $(s,t)$ even at $s=0$, with value
$(X+t)^{32}$ there. The same holds for $Q_{s,v}$ at 44.
Apply the real implicit function theorem at (5). First take the
remaining parameters to be the coefficients of the two divisors
and of the two small normalized perturbations of the powers.
For example write $P_{s,t}=(X+t)^{32}+\sum_{j<32}w_j(X+t)^j$,
where $w_j=s^{32-j}P_j$. The divisor neighborhood can therefore
be chosen **before** the lower polynomial. The cutoff on $s$ is
uniform on bounded sets of the lower coefficients on shrinking the
divisor neighborhood. In (1) and (3) the perturbation due to $R_1$
has degree at most 14 at the first step and at most 26 at the
second, even after the intermediate translation. Neither that
perturbation nor $R_2$ changes any equation or guard. The same
argument applies to $R$ in (2). This proves all closure conclusions.
The nonsingular six-variable block at the first system and the
explicit quartic pivot at the third imply transverse motion of
the plane. Compactness gives the stated uniformity of the true
seven-product assertion.

To see the source gap assertion in (3), undo its translation and
scaling. The resulting source is $P+(b/s^{28})X^4$. By
[PLANE-GAPS §2](PLANE-GAPS.md) a horizontal line through a gap
point misses every horizontal closure line and meets only finitely
many nonhorizontal ones at the stated general high data. Since
$|b|/s^{28}\to\infty$, the new source eventually lies in $H_6$.

### An exact-cost variant for low-cost inputs

The horizontal move in (3) need not be used for a special input
that already costs at most six. Any degree-32 five-gate program
doubles at every step, so after centering its second space
contains $X^4$ by the next-coefficient rule. Cost five is unchanged
on that line. If a cost-six input has a horizontal program it
also stays at six there, since a cost-five point would recover the
original with five products.

Otherwise choose the actual second direction from a minimum
program, either $X^3$ or $X^4+\beta X^3$. Every point on its
line still has cost six. A five-gate point would supply a
horizontal six-gate realization of the original by one more
product $X\cdot X^2$. Under the scaling convention of §1 the two
directions become $(X+t)^3$ or $(X+t)^4+\beta s(X+t)^3$, up to
nonzero scalars. The plane pivots are respectively one and
$-84t/11+\beta s$ at $D_*$, both nonzero for small $s$ at the
chosen solution. After solving, row 15 takes exactly the required
value. The only change above it is in row 16, which is invisible
also to the derivative and position guards. This last argument
uses the independence of these tests from row 16 established
in LOG-PAIR-44 and the arithmetic proof. Both conclusions (1)
therefore persist with the chosen line. For a nonhorizontal
direction the neighborhood of divisors is the one where the
limiting pure-quartic pivot stays nonzero, and the upper bound
on $s$ may depend on the chosen direction.

## 3. Logical consequences

For each fixed divisor in $\mathcal U$, on **every** lower affine
orbit at either 32 or 44 one can find a representative for which
the entire remainder fiber avoids the upper gap. This covers every
component of a hypothetical lower gap. Formula (3) gives a member
of $H_6$ with the analogous property at **both** higher budgets,
if $H_6$ is nonempty. Indeed one may take the initial point with
general high data by openness.

Consequently a rule asserting that *every* lower gap point has
*some* upper gap remainder for such a fixed divisor would already
imply that the lower gap is empty. In the reverse direction
[AFFINE-GAPS](AFFINE-GAPS.md) places the quotient of a suitable
translate of any upper target in the regular interior below.
All these statements concern the joint real images. The proofs impose
no common prefix and no boundedness condition on possible inverses.
They do not exhibit an input in any $H_j$. They leave open whether
a gap at another point of the other budget must exist.

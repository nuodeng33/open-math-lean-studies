# Bounded weak pencils on the eight rays at degree 44

This note uses the centered monic target and real two-correction model of
[SEVEN-CIRCLE](SEVEN-CIRCLE.md). The target $Y$ is general. For a bounded polar pair with merging
positions use [the zero-spacing charts](SEVEN-SPACING.md). We assume **only** bounded weak
data $H,L,F,G$, bounded real positions, and the prefix residue bounded
away from zero. The actual input differences and terminal old shifts need
not be bounded. Pass to a subsequence whenever taking limits. The result
classifies limits on the four lines of [SEVEN-CIRCLE](SEVEN-CIRCLE.md), with either sign on
each line. Position order and the sign refinements in §8 give the rays.

**Result.** For separated positions there are six types of unbounded
limits in §3. For merging positions the entire list beyond the ordinary
bounded polar chart consists of the eight rows of §4. In particular
merging on the D line admits **no diverging input difference at either
position**. The D exceptions are different finite lifts of the same
limiting square, with unbounded division by the spacing. On the E line
and the two single-mark lines a diverging input difference at merging
can only go in the $X$ direction. The extra quadratic condition on the
quartic-coefficient escape in §2 rules out that type on the side where
$h$ and $h_*$ have the same sign.

The tables give genuine boundary models. On the ordinary real parts
specified below each model admits exact approaching outputs at the
**same** $Y$. All displayed boundary maps have full generic rank, as
checked by [ray_rank.py](ray_rank.py). Thus one cannot exclude these possibilities
solely by discarding a proper algebraic subset of targets. No assertion
is made that a given component containing the certified circle reaches
any specified model.

## 1. Independent coordinates and the permitted dimension

Let $L=X^4+lX^2+mX$, let $H$ be the centered monic octic with no
constant, and set
$$
 U=(H,L,X^2,X),\qquad T=HL,\qquad
 V=\langle T,U,1\rangle,\qquad
 (u,v)=(H_6-2l,H_5-2m),\quad h=\operatorname{res}(H/L),\quad
 j=uv-2h .
$$
The small letters $u,v$ denote the structure constants after
subtracting twice the quartic entries from the two octic coefficients. Use the six lower classes
$(H^2,HX^2,HX,LX^2,LX,X^3)$ of [PENCIL-44](PENCIL-44.md) and write
$$
 F=T^2+TP+[M]+f,\qquad G=TR+[N]+g,\qquad Y=FG+W .
$$
Here $P,R$ have coordinates on $U$, with $R_H=1$, and $f,g,W\in V$.
In square coordinates the pencil is
$$
 \begin{aligned}
 q(r,s,x,y)&=(r^2,2rx,2ry,2sx-us^2,2sy-vs^2,2xy-hs^2),\\
 S(\ell)&=q(P+\ell R)-4(M+\ell N)=(p,a,b,c,d,e).
 \end{aligned}
$$
A lift at position $\ell$ with correction $\mu$ means
$F+\ell G$ is the product class plus $\mu HX$. Its input difference
has coordinates $z=(r,s,x,y)$ with
$$
 q(z)=(p,a,\widehat b,c,d,e),\qquad
                    \widehat b=b+4\mu .
$$
Write $\bar q,\bar S$ for deletion of the third coordinate. Let
$\ell_1,\ell_2$ be the two positions, $\delta=\ell_1-\ell_2\ne0$.
The corrections $a_0,b_0$ of [SEVEN-CIRCLE](SEVEN-CIRCLE.md) satisfy
$$
   \kappa=\delta^2/16,\quad \beta=-(\ell_1+\ell_2)/2,\quad
   a_0=(\mu_1+\mu_2)/2,\qquad b_0=(\mu_1-\mu_2)/\delta .
$$
The four lines impose one of the following relations
$$
 \mathsf D:\ \mu_1=\mu_2,\qquad
 \mathsf E:\ \mu_1=-\mu_2,\qquad
 \mathsf L:\ \mu_1=0,\qquad
 \mathsf R:\ \mu_2=0 .
$$
The subscripts may be exchanged when the position order is exchanged.

All coordinates of the weak chart stay bounded under the hypotheses.
This follows by continuous linear inversion in the basis of [PENCIL-44](PENCIL-44.md)
at $h\ne0$, and $W=Y-FG$. The polar mean and cross directions are fixed
by $P,R,\beta$. In increasing or decreasing order choose signs for the
two differences $z_i$. The polar difference variables are
$(z_1+z_2)/4$ and $(z_1-z_2)/\delta$. The old shifts in the corrected
factors are subsequently recovered by subtraction. Consequently, in
the merging case, bounded $z_i$ with $z_1-z_2=O(\delta)$ after signs
give a bounded polar chart, including $b_0$ by the third square entry.

The universal weak coordinates have dimension $8+7+12+18=45$.
For separated positions the two six-vectors $S(\ell_i)$ are freely
prescribable by $M,N$. Including both positions gives dimension 47.
For a common position use $S,\dot S$ there, independent by the same
affine interpolation, with a dot denoting the **position derivative**
at the limiting weak point. This gives dimension 46. In particular
$$
   \lim \frac{S(\ell_1)-S(\ell_2)}{\delta}=\dot S
$$
even if the other parameters converge much more slowly.
The numbers $u,v,h$ are independent prefix coordinates. Thus conditions
of codimension greater than four in the first setting or greater than
three in the second setting have nondominant image in the 43-dimensional
target. We use this fact to discard finitely many proper algebraic
subconditions in the tables. All dimension counts concern the limiting
data, without any boundedness restriction on the original program.

## 2. The three possible input escapes

In a single lift $r^2=p$ is bounded. The following alternatives exhaust
unbounded $z$. All capital letters in the local formulas are auxiliary
scalars, separate from the polynomial symbols above.

* **$\mathsf Q$**, $|s|\to\infty$. Set $\eta=s^{-2}$ and $A=rs$.
  The equations for $c,d$ give
  $2x=us+c/s,\ 2y=vs+d/s$. Hence exactly
  $$
      j=\eta(2e-ud-vc)-\eta^2 cd,\quad
      p=\eta A^2,\quad a=A(u+c\eta),\quad
      \widehat b=A(v+d\eta).
  $$
  Thus $j\to0$, both $u,v$ have nonzero limits, $A$ is bounded
  and the limit has $p=0,\ \widehat b=va/u$. For two such limits
  write $k_i=2e_i-ud_i-vc_i$. On the ordinary locus the two $k_i$
  must have the same sign and $\eta_1/\eta_2\to k_2/k_1$.
  Using $h=7uv/11+h_*$ from [LOG-CONE-44](LOG-CONE-44.md) gives
  $h=-11h_*/3$ at any such limit.
* **$\mathsf S$**, $|x|\to\infty$ with $s$ bounded.
  Then $r,s,y=O(1/|x|)$. Put $\eta=x^{-2}$ and
  $(A,B,C)=(rx,sx,xy)$. The exact formulas are
  $$
      (p,a,\widehat b,c,d,e)
       =(\eta A^2,2A,2\eta AC,2B-u\eta B^2,
                    \eta(2BC-vB^2),2C-h\eta B^2).
  $$
  The limit has $p=d=\widehat b=0$.
* **$\mathsf X$ or $\mathsf Z$**, $|y|\to\infty$ with $s$ bounded.
  Then $s,x=O(1/|y|)$. Put $\rho=1/y,\ \eta=\rho^2$,
  $B=sy,\ C=xy,\ \phi=ry$. Then
  $$
   p=r^2,\quad a=2r C\rho,\quad \widehat b=2\phi,\quad
   c=\eta(2BC-uB^2),\qquad d=2B-v\eta B^2,\quad e=2C-h\eta B^2 .
                                                               \tag{1}
  $$
  The limit has $a=c=0$. Use $\mathsf X$ for bounded $\mu$,
  which forces $p=0$ as well. Use $\mathsf Z$ for $|\mu|\to\infty$.
  Only in the separated ordinary table does $\mathsf Z$ by definition
  additionally have $p>0$.

When $s$ stays bounded, $xy$ is bounded by the last square entry.
Thus the last two alternatives cannot overlap along one escaping
sequence. Subsequences give the asserted trichotomy.

## 3. Separated positions

Use $\mathsf O$ for an ordinary finite lift. For an $\mathsf O$ choose
four input-difference entries and use $\bar q$ and
$b=2ry-4\mu$. For $\mathsf S,\mathsf Q$ use the limiting formulas in
§2 with $b=\widehat b-4\mu$. The $\mathsf X$ data have
$p=a=c=0$ with $b,d,e$ independent. For $\mathsf Z$ use
$a=c=0$ with $p>0$ and $b,d,e$ independent.

| Positions, up to exchange | Lines | Extra condition |
| --- | --- | --- |
| $\mathsf O,\mathsf S$ | all four | |
| $\mathsf O,\mathsf Q$ | all four | $j=0$ |
| $\mathsf O,\mathsf X$ | $\mathsf D,\mathsf E,\mathsf R$ | |
| $\mathsf Q,\mathsf Q$ | all four | $j=0,\ k_1 k_2>0$ |
| $\mathsf Z,\mathsf Z$ | $\mathsf D,\mathsf E$ | |
| $\mathsf O,\mathsf Z$ | $\mathsf L$ | |

Here a free bounded correction in the first four rows is one scalar
subject to the specified line relation. In $\mathsf O,\mathsf X$ it
is the ordinary correction. In the last two rows the sign on an
unbounded ray can be chosen.

Indeed in a free six-vector the projected marks
$\mathsf O,\mathsf S,\mathsf Q$ cost respectively $1,2,1$ conditions
before imposing the line relation, plus the single prefix condition
$j=0$ if any $\mathsf Q$ occurs. Each has a determined $\widehat b$
on a given lift and an independent label $b$. Imposing the line
relation therefore costs one more. The $\mathsf X$ type costs three
with $\widehat b$ still free. A divergent correction costs at least
two, or three if $p=0$. Matching divergent corrections requires two
of them on $\mathsf D,\mathsf E$, while on a single-mark line the
other mark already costs at least two. These counts give precisely
the table. Degenerate finite lifts cost a further condition in their
four input entries. All finite positions with both lifts bounded
give bounded polar parameters when separated.

For the reverse construction use positive $\eta\to0$ in each
$\mathsf S$ chart. For $\mathsf Q$ use $j$ as a small parameter with
the specified common sign, solving independently for each $\eta$ in §2
by its nonzero pivot $k_i$. Set $h=(uv-j)/2$ and update the prefix
accordingly. For $\mathsf X$ choose $\rho\to0$, solve (1) for $B,C$
by $d,e$, then set $r=(b+4\mu)\rho/2$. Keep the required bounded
corrections on the indicated line and compute $b$ in
$\mathsf O,\mathsf Q,\mathsf S$ accordingly. For $\mathsf Z$ take the
diverging $\mu$ to be a signed reciprocal of the small parameter,
with the prescribed relative sign in the double case. Use $r=\sqrt p$
and $\rho=2r/(b+4\mu)$, again solving for $B,C$ in (1).
All weak data extend analytically by the independent interpolation
of §1. Section 7 explains the final exact-target adjustment.

## 4. Merging positions

In the table take arbitrary $\dot S$ except for the indicated
constraints and the real sign conditions in §6. Each row has exactly
three independent scalar constraints, counting any restriction on
$b$. The two single-mark lines are denoted collectively by
$\mathsf L/\mathsf R$.

| Row | Limiting data | Lines |
| --- | --- | --- |
| I | $p>0,\ x\ne0$, two projected lifts from (2) | $\mathsf E,\mathsf L/\mathsf R$ |
| II | $p>0,\ x=0,\ s\ne0$, two lifts from (3) | $\mathsf D,\mathsf E,\mathsf L/\mathsf R$ |
| III | $p=a=b=0$, two positive roots of (4) | $\mathsf E,\mathsf L/\mathsf R$ |
| IV | $p=a=\dot p=0$, two positive roots of (4) | $\mathsf D$ |
| V | $p=a=vc-ud=0$, two positive roots of (4) | $\mathsf D$ |
| VI | $p>0,\ a=c=\dot c=0$ | $\mathsf E$ |
| VII | $p>0,\ a=c=e=0$ | $\mathsf E$ |
| VIII | $p=a=c=0$ | $\mathsf E,\mathsf L/\mathsf R$ |

The first five rows have distinct finite limits of the two
differences even up to sign. In VI and VII both $|y_i|$ diverge.
In VIII either one or both diverge. There is no additional
$\mathsf S$ or $\mathsf Q$ case for merging positions.

Write $z_i=(r_i,s_i,x_i,y_i)$ for the two limiting finite lifts
in I–V. In I fix $r=\sqrt p$ and $x=a/(2r)$. Then
$$
 \begin{gathered}
 s_1+s_2=2x/u,\quad c=u s_1s_2,\quad
 e=vx(s_1+s_2)-h(s_1^2+s_1s_2+s_2^2),\\
 y_i=(e+h s_i^2)/(2x),\quad d=2s_1 y_1-vs_1^2 .
                                                               \tag{2}
 \end{gathered}
$$
Require real distinct $s_1,s_2$. In II take
$$
 z_1=(r,s,0,y),\quad z_2=(r,-s,0,-y),\qquad
 c=-us^2,\quad e=-hs^2,\quad d=2sy-vs^2 .                         \tag{3}
$$
The D case has $y=0$ and $b$ free. Otherwise $y\ne0$ generally.
In I and II the E line fixes $b=r(y_1+y_2)$, and the single-mark
line fixes $b=2ry_i$ for the exact mark. In III–V the nonzero
$s_i$ may be taken positive and $s_i^2$ are the distinct roots of
$$
        j Z^2+(ud+vc-2e)Z+cd=0,\qquad
        x_i=(c+us_i^2)/(2s_i),\quad y_i=(d+vs_i^2)/(2s_i).
                                                               \tag{4}
$$

### Finite lifts at a common position

First suppose the limiting differences agree after input exchange.
For line D the full square values have difference $O(\delta)$, so
a locally immersive full square at the limiting difference implies
$z_1-z_2=O(\delta)$ by a smooth left inverse. For the other lines
the same conclusion follows if the projected square is immersive.
In the latter case a common lift also requires $b=\widehat b$ at
the limit, one independent scalar restriction.

For $r>0$, $p,a$ recover $r,x$. At $x\ne0$ take $s,e$ for the other
two variables. Rank failure for the projected square requires both
$\partial_s c=0$ and $\partial_s d=0$ with $r,x,e$ fixed.
These are independent where possible since $s=x/u$ and the latter
equation fixes $e$. Thus the projected image has codimension at least
three in its five entries, and $b=\widehat b$ removes this case.
At $x=0,s\ne0$ one can use $e,d$ to recover $s,y$ locally.
If $x=s=0$ then $a=c=d=e=0$, already four constraints.
For the full square at $r>0$, first recover $x,y$ and then $s$
by any nonzero derivative in $c,d,e$. The only failure requires
$x=y=s=0$.

At $r=0$ one has $p=a=0$. The case $s=0$ additionally has $c=d=0$.
For $s\ne0$ the projected rank is four whenever $x\ne0$ and (4) is
simple at the indicated root, which suffices after $b=\widehat b=0$
on the other lines. The D line needs an extra argument also covering
distinct limits. If $vc-ud\ne0$ then
$$
       v a-u\widehat b=(r/s)(vc-ud).
$$
Thus the difference of the two $r/s$ values is $O(\delta)$.
Using $a=(r/s)(c+u s^2)$ and its companion for $\widehat b$ gives
a difference $O(\delta)$ also for $rs$. Subtracting and using signs
$s_i>0$ gives $r_1-r_2=O(\delta)$, hence $\dot p=0$.
For example the product of the first $r/s$ with
$s_1^2-s_2^2$ is $O(\delta)$, which proves the stated estimate.
Consequently the D line already requires the three independent
conditions in IV or V. A repeated root or a rank failure at a
common lift is excluded on their general loci, and a common lift
therefore folds back to the bounded chart.

For distinct lifts and $r>0$ comparison of $c,d,e$ gives exactly
(2) or (3). In (2), $s_1^2\ne s_2^2$, so the two $\widehat b$
values differ. In (3) equality of the two requires $y=0$.
For $r=0$ distinct finite lifts give (4) with the restrictions
already proved. Cases such as $j=0$, vanishing $cd$ or a double root
in III–V are additional proper restrictions and are absent for a
general target.

### Excluding the remaining quartic and quadratic input escapes

At an $\mathsf S$ limit use its four coordinates in §2. The projection
to the five entries of $\bar S$ is a local immersion unless
$A=0$ and $2BC-vB^2=0$. Those cost two more conditions after
$p=d=0$. The limiting lift is unique in that chart. At a
$\mathsf Q$ limit use $\eta,A,c,d,e$ with $j$ determined as in §2,
including the moving prefix. The map to $(j,\bar S)$ is immersive
unless $A=0$ and $2e-ud-vc=0$. Again these cost two more conditions.
The limiting chart point is unique as $u\ne0$.

In either chart, when both lifts tend to this same point, the
secant $(0,\dot{\bar S})$ with the prefix frozen must lie in the
tangent space. This costs one independent condition on the position
derivatives. For $\mathsf S$ this follows from immersion and
codimension one in the five-vector. For $\mathsf Q$ one uses
$2e-ud-vc\ne0$ on its ordinary stratum, so at fixed $j$ the tangent
requires $\dot p=0$. In the exceptional case $2e-ud-vc=0$ but
$A\ne0$, the frozen-prefix tangent can instead be unrestricted.
This exceptional case has already spent a third condition.
Either way the D line further requires that $\dot b$ be the derivative
of the recovered $\widehat b$, and the other lines require
$b=\widehat b$. These are independent fourth conditions.
Here the derivative of the recovered $\widehat b$ exists because
each chart has a smooth local left inverse at the points in use.

An $\mathsf S$ and a $\mathsf Q$ limit together require $p=d=j=0$.
Their $\widehat b$ values differ generally. Every line requires a
further condition. With a finite lift instead, either escape type
forces $p=a=0$ plus $d=0$ or $j=0$ respectively. The other lines
require $b=0$. On D the finite lift has $y\ne0$ generally. Writing
its first entry as $r_f$, the escaping chart satisfies
$a_{\rm esc}=O(|r_f|+|\delta|)$ and
$\widehat b_{\rm esc}-\widehat b_f=O(\delta)$.
For $\mathsf S$ use $\widehat b_{\rm esc}=O(\eta a_{\rm esc})$
to obtain $r_f=O(\delta)$. For $\mathsf Q$ use instead
$\widehat b_{\rm esc}-(v/u)a_{\rm esc}=O(\eta a_{\rm esc})$ and
$vx_f-uy_f\ne0$. The last inequality is
equivalent to $vc-ud\ne0$ at the finite lift. Again $r_f=O(\delta)$.
In both cases $p_{\rm esc}=O(\eta a_{\rm esc}^2)$, forcing
$\dot p=0$, a fourth condition. Finally either escape type together
with $|y|\to\infty$ requires at least four constraints.

## 5. Merging in the linear input direction

Suppose $|y_1|\to\infty$, so (1) gives $a=c=0$ at the limit.
Write $B_i=s_i y_i,\ C_i=x_i y_i$ on each such lift.

### Positive limiting $p$

Choose the signs of the input differences so $r_i\to r=\sqrt p>0$.
An escaping lift has unbounded correction. Its companion cannot be a
bounded finite lift except on a single-mark line. A finite lift would
have $x=0$ and $us^2=0$. With $s\ne0$ this costs $u=0$, and the exact
finite mark then costs one more condition on $b$. With $s=0$ we
already have $d=e=0$. Thus both $|y_i|$ diverge and only D or E
can occur.

The last two equations of (1) recover $B,C$ analytically from
$d,e,\eta$ near $\eta=0$. On D the difference of $r_i/\rho_i$
is $O(\delta)$, so $\rho_1-\rho_2=O(\rho_1\delta)$.
Consequently $a,c$ both have zero position derivative, impossible.
On E, $r_1/\rho_1+r_2/\rho_2\to b$ and
$\rho_2/\rho_1\to-1$. For $e\ne0$ the $a$ difference is asymptotic
to $2re\rho_1$, forcing $\rho_1=O(\delta)$. The $c$ difference is
then $O(\delta^2)$, giving VI. At $e=0$ we get VII directly.

The scales on the two ordinary strata are
$$
 \begin{array}{ll}
 \text{VI}:&\displaystyle
      \delta\sim 2re\rho_1/\dot a,\\[2mm]
 \text{VII}:&\displaystyle
      \delta\sim-2bK_0\rho_1^3/(r\dot c),\qquad K_0=-ud^2/4 .
 \end{array}                                                        \tag{5}
$$
For the second formula use
$\rho_2=-\rho_1-(b/r+o(1))\rho_1^2+O(\delta\rho_1)$.
Subtracting the two $c$ equations in (1) gives
$\delta=O(\rho_1^3)$ since $\dot c\ne0$ and
$\eta_1-\eta_2=O(\rho_1^3+|\delta|\rho_1^2)$.
Now the leading coefficient of the difference gives (5).

### Zero limiting $p$

We are in VIII, with $p=a=c=0$. Work generally there, in particular
$$
       d e b j u\dot p\dot c\ne0,\qquad K_0=d(2e-ud)/4\ne0 .
$$
A finite companion must have $s^2=(2e-ud)/j>0$ by (4). It has
$x=us/2\ne0$. In that mixed case on D the estimates from (1) are
$$
 |r_f|=O(|\phi_1|\eta_1+|\delta|),\qquad
 |\phi_1|=O(|r_f|+|\delta|).
$$
These give both quantities $O(\delta)$, contradicting
$\dot p\ne0$. On E necessarily $\phi_1\to b$.
On a single-mark line only the escaping mark can be exact,
and $\phi_1\to b/2$. In these two cases
$r_f=O(\eta_1+|\delta|)$ and
$$
                   \eta_1/\delta\longrightarrow
                   \dot p/\phi_1(0)^2 .                            \tag{6}
$$
Indeed the finite square $p_f=r_f^2$ is of second order in the two
small quantities and the escaping square is $\phi_1^2\eta_1$.
This also determines the position order of the mixed case.

When both lifts escape, (1) recovers $\eta,B,C$ analytically
from $c,d,e$, since the remaining derivative of $c$ in $\eta$
is $K_0$. Use the exact cone coordinates
$$
        P=p,\qquad Q=a/(2C),\qquad R=\eta,\qquad
        (P,Q,R)=(\phi^2R,\phi R,R),\qquad R>0 .
$$
The limiting secant coordinates are
$$
           P'=\dot p,\qquad Q'=\dot a/e,\qquad R'=\dot c/K_0 .
$$
We may impose $R'\ne0,\ P'R'-(Q')^2\ne0$.
On D, $\Delta\phi=O(\delta)$ and $R'\ne0$ force $\phi_i$
bounded by the $Q$ secant. The resulting secant is rank one, a
contradiction. On E the sum of the two $\phi_i$ is bounded, so
divergence would give opposite signs and
$|Q_1-Q_2|\gg |R_1-R_2|$, again impossible.
On a single-mark line take $\phi_1\to b/2$. If $|\phi_2|\to\infty$
then $R_2=o(|\delta|)$ and $Q_2=o(|\delta|)$, forcing
$Q'=(b/2)R'$. To see the estimates, if $R_2/|\delta|$ does not
tend to zero then $R_1=O(R_2)$ on a subsequence, contradicting
the $Q$ secant. Once $R_i=O(|\delta|)$ the $P$ secant gives
$P_2=O(|\delta|)$ and $Q_2=P_2/\phi_2$. The forced equality is an
extra nontrivial condition on the freely varying derivative.
Thus **all** $\phi_i$ in this case stay bounded.

Denote their limits by $\phi_1,\phi_2$ again. The exact secant
obeys
$$
         P'-(\phi_1+\phi_2)Q'+\phi_1\phi_2 R'=0 .
$$
Set
$$
 z_*=Q'/R',\qquad w_*=\frac{(Q')^2-P'R'}{(R')^2}.
$$
One has $w_*>0$, since the determinant of a difference of two
positive rank-one matrices of order two is nonpositive. The
ordinary real tests are therefore
$$
 \begin{gathered}
       (\phi_1-z_*)(\phi_2-z_*)=w_*,\\
 \mathsf E:\quad \phi_1+\phi_2=b,\qquad
                (b-2z_*)^2>4w_*,\\
 \mathsf L:\quad \phi_1=b/2,\qquad
                \phi_2=z_*+w_*/(b/2-z_*).
 \end{gathered}                                                     \tag{7}
$$
For $\mathsf R$ interchange the positions. Equal limits of the
$\phi_i$ or a zero denominator would impose a further algebraic
condition on the independent secant and $b$. Finally
$$
 \eta_1/\delta\to L_1=\frac{Q'-\phi_2 R'}{\phi_1-\phi_2},\qquad
 \eta_2/\delta\to L_2=\frac{Q'-\phi_1 R'}{\phi_1-\phi_2}.            \tag{8}
$$
These limits have the same nonzero sign by (7), fixing the sign
of $\delta$. This finishes necessity, including both real
alternatives at VIII.

## 6. Real secants for the merging table

Here the positions are $\ell_2=\ell,\ \ell_1=\ell+\delta$.
To construct the required weak arc it suffices to prescribe two
actual projected square vectors with the correct common value
and first divided difference. Indeed solve for $M,N$ by §1,
using the prescribed value at $\ell$ and the divided difference
after subtracting the known quadratic term.
For E or a single-mark line prescribe $b_1-b_2=\delta\dot b$
and impose respectively
$$
 b_1+b_2=\widehat b_1+\widehat b_2,\qquad
 b_1=\widehat b_1,\qquad b_2=\widehat b_2 ,
$$
using just the applicable second equation. For D use one common
correction, so the $b$ difference must be that of the actual
third square entries. In each construction the vectors and divided
differences are real analytic at the origin in the small parameter,
also in the displayed ordinary base data. It is enough that the
secants have the prescribed limits. Division by $\delta$ removes
a vanishing to the order of this known power, with a unit coefficient.

**I and II.** In I the two projected square branches are transverse.
Using $(p,a,c,e)$ as coordinates on each branch, the two $d$ values
have derivatives $s_i/x$ in $e$, which are different. In II for E
or a single-mark line, use $(p,a,d,e)$ instead. At $x=0$ the derivative
of $c-ue/h$ in $x$ with the other recovered entries fixed is
$2(s-uy/h)$, opposite at the two lifts and nonzero generally.
Thus the differential of the difference of projected squares is
onto in both cases. In II for D the full squares at $(r,\pm s,0,0)$
have tangent spaces spanning all six coordinates. The $x,y$ columns
give both a common and an opposite direction, the $r$ column gives
$p$ and the $s$ column supplies the last coordinate since $hs\ne0$.
Vary both input lists linearly in $\delta$ using a right inverse of
the corresponding differential. This realizes all required first
differences. On D choose the common $\mu=-b/4$.

**III and IV.** Use the two simple positive roots in (4), with their
$x_i,y_i$ recovered from $(c_i,d_i,e_i)$ which have the prescribed
first differences. On IV set $r_i=\delta A_i$ with
$$
            2A_1(x_1,y_1)-2A_2(x_2,y_2)=(\dot a,\dot b).
$$
The determinant is nonzero by $vc-ud\ne0$ and the distinct roots.
This gives $\dot p=0$ and the required D correction.
On III let $\delta=\sigma\epsilon^2,\ \sigma=\pm1$.
Use $r_i=\epsilon A_i+\epsilon^2 B_i$ with
$$
         A_1 x_1=A_2 x_2,\qquad A_1^2-A_2^2=\sigma\dot p .
$$
Both $x_i$ are nonzero with different squares generally. Choose
the order or $\sigma$ for a real nonzero solution. The second-order
terms $B_i$ give the prescribed $\dot a$. Recover $b_i$ as above.
The sign of the nonzero first-order difference of the third square
entries is reversible by negating both $A_i$. Here nonvanishing
again uses $vc-ud\ne0$.

**V.** Use the same square-root scale but now
$A_1(x_1,y_1)=A_2(x_2,y_2)$. The vectors are parallel and have
different lengths. Indeed $(c,d)$ is proportional to $(u,v)$ and
$2(x_1y_1-x_2y_2)=h(s_1^2-s_2^2)\ne0$. Choose $\sigma$ as in III.
Allow the two triples $(c_i,d_i,e_i)$ a **common** change of order
$\epsilon$ transverse to $vc-ud=0$, and prescribe their differences
at order $\epsilon^2$. At order two in $(a,\widehat b)$ the $B_i$
supply the parallel direction and this common change supplies a
transverse direction. To check the latter, the determinant of the
two vectors $(x_i,y_i)$ is
$(vc-ud)(s_2^2-s_1^2)/(4s_1s_2)$.
Its transverse derivative is nonzero. This realizes $(\dot a,\dot b)$
and gives the full D secant. In III–V the labels of the two roots
can be interchanged when a specific order is desired.

**VI and VII.** Take $\rho_1=\epsilon$, $p_2=p$,
$p_1=p+\delta\dot p$ and $r_i=\sqrt{p_i}$. Set
$b_2=b,\ b_1=b+\delta\dot b$ and recover $\rho_2$ from
$r_2/\rho_2=(b_1+b_2)/2-r_1/\rho_1$.
Use (5) as the definition of $\delta$ with the displayed leading
term only. Use $d_2=d$ and the prescribed $d,e$ differences.
In VI take $e_2=e$. In VII take $e_2=E_0\epsilon^2$.
Then $a_1-a_2$ has cubic coefficient
$2r(E_0+h d^2/4)$, setting $E_0$ by the desired $\dot a$.
Equations (1) give the required remaining entries. The sign of
$\epsilon$ can arrange the positive position order.

**VIII, mixed.** The first position is the escaping one. Take
$\phi_1=b$ on E, $\phi_1=b/2$ on the single-mark line where this
position is exact. Put $\eta_1=\epsilon^2$ and
$\delta=\eta_1\phi_1^2/\dot p$. Use (1) at the first position,
with the limiting $d,e$ and with $r_1=\phi_1\epsilon$.
Choose $c_2,d_2,e_2$ by the desired differences and take the
simple positive root near $s_2^2=(2e-ud)/j$ by (4).
Then $x_2\ne0$. Choose $r_2=(a_1-\delta\dot a)/(2x_2)$.
It is $O(\epsilon^2)$, so the first $p$ difference is correct.
Recover the $b$ labels as above. On a single-mark line (6) fixes
which position can be the exact one.

**VIII, both escaping.** Take the $\phi_i$ of (7) and put
$\delta=\operatorname{sgn}(L_1)\epsilon^2,\ \eta_i=\delta L_i$,
using (8). Take $\rho_i$ to be either signed linear square root,
$r_i=\rho_i\phi_i$. Solve the last two equations of (1) on the
desired $d,e$ secants and supply the $b$ labels. Equations (7)–(8)
then give the prescribed $p,a,c$ differences.

In every case the limiting pair has either a diverging input or
finite differences which are distinct up to sign. It cannot be
converted to a bounded polar pair by exchanging inputs or positions.

## 7. Why the target can be held exactly fixed

The boundary charts of §§3–6 are rational in 43 variables before fixing
the target, using the two free six-vectors at separated positions
or the value and derivative at a merging position in §1.
For example, in I use $r,x,s_1$ with unrestricted derivative.
In II on D use $r,s,b$, while on E or a single-mark line use $r,s,y$.
In III–V the finite roots of (4) need not be adjoined in the base
coordinates. Choose them locally analytically on the simple real
locus. In VIII use $b,d,e$ with unrestricted derivative. A real sign
test restricts the base to an open subset and does not change the
parameter count.

At any such chart admitting a full-rank point, the critical locus
has dimension at most 42, and its image in the target is nondominant.
A fixed proper algebraic exceptional subcondition on any chart is
also absent at all inverses of a general target. Thus, at a general
target, the inverse function theorem on the 43 base parameters makes
the analytic constructions of §§3 and 6 exact at **that same target**
for all sufficiently small nonzero real parameters on the indicated
side. One solves for the 43 base parameters with the small parameter
free. The projection to $Y$ uses the whole expression $FG+W$ after
interpolation. Higher rows were never discarded. Real strict signs
and nonvanishing pivots persist, and the two distinct positions at
each nonzero parameter reconstruct the real polar formulas in §1.

The script [ray_rank.py](ray_rank.py) checks the following nonzero determinants
modulo 1009, using forward differentiation. It constructs the entire
limiting map in each case, evaluating at $X=0,\ldots,42$. This evaluation
detects all 43 independent variations since rows 44 and 43 are fixed.
Rows with the same limiting map have a single rank test. In the
separated table the code letters X,F,Y denote respectively the
types $\mathsf S,\mathsf Q,\mathsf X$ of this note.

| Separated row | Code | D | E | L | R |
| --- | --- | ---: | ---: | ---: | ---: |
| 1 | s_OX | 826 | 966 | 32 | 886 |
| 2 | s_OF | 551 | 854 | 521 | 123 |
| 3 | s_OY | 421 | 421 | | 421 |
| 4 | s_FF | 403 | 968 | 617 | 593 |
| 5 | s_ZZ | 911 | 911 | | |
| 6 | s_OZ | | | 638 | |

| Merging row | Code | D | E | Single |
| --- | --- | ---: | ---: | ---: |
| I | two | | 283 | 257 |
| II | zero | 409 | 792 | 595 |
| III | null | | 203 | 203 |
| IV | tangent | 19 | | |
| V | parallel | 11 | | |
| VI | escape | | 461 | |
| VII | vanish | | 487 | |
| VIII | cone | | 387 | 387 |

Nonzero minors in the indicated field certify generic rank in
characteristic zero. Use Python with NumPy and python-flint
and assertions enabled. See the [replay](ray-escape-7-replay.txt). The rank in
s_ZZ is the same for D and E since both recover independent $b_i$.
Similarly the limiting maps in III and VIII do not depend on which
listed line is used, even though the real tests can differ.

The real open parts are nonempty. In III and IV one may take
$(u,v,h)=(1,3,1)$ and $(c,d,e)=(1,2,4)$, giving roots $1,2$ of
(4). In V use $(1,3,5)$ for the last triple, giving roots $1,3$.
In VIII use $(u,v,h)=(1,3,1)$ and $(d,e)=(1,2)$ for the mixed
case. For the cone case take $(P',Q',R')=(-1,1,1)$ and $b=6$.
All strict tests survive perturbation. The other open parts are
given directly by the free real variables in the formulas. Thus
each listed type, allowing either order of the two positions,
occurs on some ordinary open set of real targets. This does not
identify the component of its inverse.

## 8. Recovering the oriented ray

In the separated table the corrections are given by the limiting
formulas in §§2–3 and the line relations. In the merging table
use $a_0=(\mu_1+\mu_2)/2$, $b_0=(\mu_1-\mu_2)/\delta$,
retaining the sign of the position difference. The following rules
involve only nonzero quantities on the ordinary parts.

* In I and II, take $\mu_i=(\widehat b_i-b)/4$ in the limit.
  The sign of $\delta$ can be chosen. In II on D one has
  $a_0=-b/4$.
* In III both corrections tend to zero. The sign of their first
  nonzero difference is reversible by the two choices of the
  simultaneous signs of $A_i$ in §6. In IV and V the D correction
  tends to $-b/4$.
* In VI and VII the sign of $b_0$ is respectively
  $\operatorname{sgn}(\dot a/e)$ and
  $-\operatorname{sgn}(bK_0\dot c)$, by (5) and
  $\mu_1\sim r/(2\rho_1)$.
* In VIII with one escaping mark listed first, $b_0$ has sign
  $\operatorname{sgn}(b\dot p)$ on either permitted line. On
  the single-mark line $a_0\to-b/8$.
* In VIII with two escaping marks use
  $\mu_i\to(2\phi_i-b)/4$ and $\operatorname{sgn}\delta
  =\operatorname{sgn}L_1$ from (7)–(8).

For single-mark lines the mark listed first is the plus position
if and only if $\delta>0$. The distinction between the limit of a
correction at a mark and the polar coefficient $b_0$ matters at
merging. A finite nonzero difference divided by the spacing can
occur even when both mark corrections stay bounded.

## 9. Pairing all unbounded D ends at merging

There is a sharper consequence for the D line. Quotient by exchange
of inputs and by exchange of positions. Fix the sign of $h$ and the
sign of $a_0$. Each merging boundary point of II, IV or V on this
line has **exactly two** local escaping half-branches over the same
general target, on these same two sign parts. They cancel modulo
two. With the orientation on the D fiber induced by polar parameter
volume and target volume, IV and V cancel over the integers.
The two contributions at II have the same sign.

Here is a local completeness check, which is needed in addition
to the existence of arcs in §6. Use $\ell_2,\delta$ near the
collision. For nonzero $\delta$ the two weak six-vectors are
equivalently the second value and the actual divided difference.
Use $\mu$ as the common D correction. After fixing input signs
choose the order by the two distinct limiting lifts. This removes
any further exchange identification on the local chart.

In II choose $r_i>0$ and the first $s_i$ positive. The rank-six
difference map of §6 permits the six components of $q(z_1)-q(z_2)$
to be used as coordinates, together with two coordinates along its
zero set. Replace them by $\delta$ times the six divided differences.
All approaching solutions in this chart have bounded new entries and
the same limiting entries, fixed by $S,\dot S$ and the chosen lifts.
The variable $\delta$ can have either sign. The limiting target map
is that of II on D, up to a regular coordinate change. It has invertible
derivative in the base variables. Hence the local solution over the
given target is exactly one graph over signed $\delta$.

In IV and V take $s_i>0$, ordering by $s_1<s_2$. The six last-three
entries $(c_i,d_i,e_i)$ of the two squares are smooth local coordinates
for their $(s_i,x_i,y_i)$ by (4). Use the second triple and the three
divided differences. In IV solve exactly for $r_1/\delta,r_2/\delta$
by the two divided differences of $a,\widehat b$. The matrix is
nonsingular by $vc-ud\ne0$. Its bounded solution forces the limiting
$p$ derivative to be zero. This is again the entire local chart,
with one graph over signed $\delta$ by the target derivative test.

In V use $\epsilon=r_1$ and write
$$
      r_2=\epsilon z,\qquad \delta=\epsilon^2 D_*,\qquad
      vc_2-ud_2=\epsilon T_*.
$$
Let $p',a',b',c',d',e'$ denote the **actual divided differences**
at nonzero spacing. Use $c_2,e_2$ and all six divided differences.
The three missing coordinates are recovered by
$$
\begin{aligned}
  1-z^2&=D_*p',\\
  2(x_1-zx_2)&=\epsilon D_*a',\\
  (va'-ub')D_*&=T_*(1/s_1-z/s_2)+
                       \epsilon D_*(vc'-ud')/s_1 .
\end{aligned}                                                        \tag{9}
$$
Indeed the last equation follows from the identity for
$va-u\widehat b$ in §4 and $vc_1-ud_1=vc_2-ud_2+\delta(vc'-ud')$.
At zero the equations first fix $z=x_1/x_2$, then
$D_*=(1-z^2)/\dot p\ne0$, and finally $T_*$, since
$$
    1/s_1-z/s_2=
        \frac{u(s_2^2-s_1^2)}{s_1(c+us_2^2)}\ne0 .
$$
These are simple pivots. In any approaching solution,
$r_1x_1-r_2x_2=O(\delta)$ and
$r_1^2-r_2^2=\delta p'$ first give
$\max |r_i|\gtrsim\sqrt{|\delta|}$ and $r_2/r_1\to x_1/x_2$.
Thus $D_*$ tends to the specified nonzero value. The third equation
forces the stated limit of $T_*$. This proves completeness of the
chart and gives one graph over signed $\epsilon$ at fixed $Y$.

Finally compute the orientation through the determinant of the
coordinate change from these local charts to the original D chart.
All factors outside the two differences, positions and old shifts
are smooth units. The mean is recovered from $P-\beta R$ by division
by two, and the two old shifts and readout undergo triangular changes
with unit diagonal, even if the translations have poles.
The factor from $(\ell_2,\delta,z_1,z_2)$ to
$(\beta,\kappa,N_{\rm polar},K_{\rm polar})$ is a nonzero constant
times $\delta^{-3}$, since the spacing derivative supplies one power
and four entries divide by $\delta$.
In II the change to actual differences of squares from divided
differences contributes $\delta^6$. In IV the three lower differences
and the two $r_i$ supply $\delta^5$. In V the three lower differences
supply $\delta^3$, and the change
$(\epsilon,z,D_*,T_*)\mapsto(r_1,r_2,\delta,vc_2-ud_2)$ supplies
$\epsilon^4$. The implicit changes from (9) are regular units by
the pivots just checked. Thus the respective net determinants have
orders $3,2,4$ in their signed parameters. The outward tangent
directions on the two halves differ by one more sign. This proves
the asserted integer signs. Exchange of the two four-dimensional
input blocks preserves volume sign, as do input sign changes,
so the comparison is well defined on the indicated quotient.

The cancellation is over the indicated bounded limiting data.
No cancellation on a particular connected component is implied. The two halves can approach the same
missing boundary from different components.

## 10. A degree-nine position equation and a real parity law

Use one ordinary weak point, without selecting either position. Regard
$p,a,b,c,d,e$ as the six entries of $S(\ell)$. Define
$$
 \begin{aligned}
 f(k)&=c-ak+upk^2,\\
 g(k)&=ad+avpk^2-2pk(e+hpk^2),\\
 D(\ell)&=p^{-2}\operatorname{Res}_k(f,g).
 \end{aligned}
$$
The last expression is a polynomial, evaluated by cancellation before
specializing even when $p=0$. It is independent of $b$. For a
projected lift with $r\ne0,\ a\ne0$ put $k=s/r$. The first equation
is just the $c$ relation. From $x=a/(2r)$ and $e=2xy-hs^2$ the
second is the $d$ relation. Conversely a real common root with
$p>0,\ a\ne0$ gives the lift by
$$
           r=\sqrt p,\quad s=kr,\quad x=a/(2r),\quad
           y=(e+hs^2)/(2x),\quad \mu=(2ry-b)/4 .
$$
The two signs of the difference give the same correction.

The resultant after removal of $p^2$ is homogeneous of degree five
in the five projected entries. It vanishes identically on $\bar q$.
Consequently its degree in $\ell$ is at most nine, since the quadratic
coefficient of $\bar S$ is $\bar q(R)$. Two useful specializations are
$$
 D\big|_{p=0}=a^4 d\,j,\qquad
 D\big|_{a=0}=4cp^2(hc-ue)^2.                                      \tag{10}
$$
The script [secant_checks.py](secant_checks.py) verifies these polynomial identities by a
symbolic resultant. It also checks the finite-lift and determinant
identities of §§4–6, the cone secants and the cubic coefficient in VII.
At $(u,v,h)=(1,3,1)$ use
$$
 S(\ell)=q(1,2,1,-1)\ell^2+(3,1,4,1,5,9)\ell+(2,6,5,3,5,8).
$$
This is allowed since both lower six-vectors are free. The resulting
polynomial has degree nine, is square-free and is coprime to $p,a$.
See the [replay](ray-escape-7-replay.txt). Thus these properties hold on a
nonempty Zariski open subset of all weak data.

On this open set require also $uj\ne0$ and $p$ square-free.
Every real root of $D$ with $p>0$ has a unique simple common linear
factor of $f,g$. Indeed at a root with $pa\ne0$ their leading
coefficients are nonzero. Two common roots counting multiplicity
would give a Sylvester matrix of corank at least two, making the
derivative of the resultant zero. Uniqueness makes the common
root real. Thus the admissible finite positions are exactly the
roots of this one polynomial on $p>0$. They always force a unique
correction. There are at most nine positions and at most 36 unordered
pairs of distinct positions.

If the monic quadratic $p$ is positive throughout, the number of
admissible positions is odd. Otherwise let $\ell_-<\ell_+$ be its
real roots. The number of distinct admissible finite positions is
odd **if and only if**
$$
                            d(\ell_-)d(\ell_+)>0 .
$$
Indeed there are an odd number of real roots of $D$ in total.
The number in the forbidden interval is odd exactly when the two
endpoint values have opposite signs, and (10) gives the test.
In particular, on the odd side every ordinary weak datum with two
admissible positions has at least a third admissible position, without
imposing a relation on its correction. A change of the parity across
an ordinary endpoint with distinct roots of $p$ requires passage through
$p=d=0$, the $\mathsf S$ condition. The factor $a^4$ cannot cause
a parity change, and changing the common sign of $j$ does not change
the product. This parity concerns the **corrected** marks. It does
not require any of their corrections to vanish. The [real crossing](WEAK-WALL.md)
at a fixed target changes the count from eight to nine. See also
[one exact position](ONE-SPECTRUM.md) and [two exact positions](POSITION-COUNTS.md).

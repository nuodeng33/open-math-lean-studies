# Every open component gives the same sign error at four products

**Verification boundary.** This note proves the full classification
classically. [The Lean bridge](Lean/SignCompetition/Bridge.lean)
checks the part needed for the negative answer. It constructs an
explicit connected stable subset of the original weights and a robust
component in the P1 presentation with the same loss infima for all
gaps. The count of all raw components and the degree-boundary argument
below are separate mathematical results.

Consider the raw coefficient space of the [MF-01 compiler](../SignBudget/Lean/SignBudget/Compiler.lean).
The inputs are $1,x$. Each of four gates appends the product of two arbitrary
real linear combinations of all earlier registers. The readout is another
arbitrary linear combination. Let

$$
 f:P\longrightarrow \mathbb R[x]_{\le16},\qquad L=\overline{f(P)}
$$

be the polynomial output and its closure in coefficient space. There are
$2(2+3+4+5)+6=34$ active real slots. The compiler also includes 20 unused
slots, which give a Euclidean product factor. Both descriptions give the
same result.

Write $O$ for the points at which every neighborhood maps onto a relative
neighborhood of the output in $L$, $R_f=\operatorname{int}_P O$, and
$M_f$ for the largest subset on which the restriction is open into $L$.
Equivalently one can repeatedly remove points failing this neighborhood
test in the surviving source, keeping $L$ fixed. Here one step suffices.

**Theorem.** The three sets $O,R_f,M_f$ coincide. They have $2^{10}$
path components in the raw ordered coefficient space. Their distinct
closed outputs are precisely the two sets

$$
 B_\pm=\overline{\{p\in f(P):\ \pm [x^{16}]p>0\}} .
$$

For **every** component $C$ and **every** $0<\delta<1$,

$$
 \inf_{\theta\in C}\mathcal E_\delta(f(\theta))
 = E(4,\delta),\qquad
 \mathcal E_\delta(p)=\max_{\delta\le x\le1}
 \max\{|p(x)-1|,\ |p(-x)+1|\}.
$$

Thus fixing one component before learning the gap incurs zero loss at
this budget. The statement concerns an infimum with the coefficients
free to vary inside that component. It implies equality for every
strict error threshold. It does not assert attainment at equality or
a single continuous choice of optimal coefficients as a function of
$\delta$. The proof below is an elementary real-variable argument.

## 1. Coordinates at degree sixteen

Use $\lambda=[x^{16}]p$. If a first failure of degree doubling occurs at
gate $j\ge2$, at least one operand has degree at most $2^{j-2}$, since
there is only one preceding register of degree $2^{j-1}$. Its product
has degree at most $3\cdot2^{j-2}$, leaving degree at most 12 after all
four gates. Failure at gate one or a zero final readout coefficient
also leaves degree at most 12. Consequently any attainable polynomial
has degree sixteen or at most twelve.

Suppose $\lambda\ne0$. Each of the eight operands then has a nonzero
leading coefficient. Divide by these eight coefficients when describing
the operands, and retain the coefficients as separate coordinates.
Divide the output by $\lambda$. Define the centered variable

$$
 X=x+a,\qquad a=\frac{[x^{15}]p}{16\lambda}.
$$

The first gate gives the span of $1,X,X^2$. The monic quartic of gate
two has zero cubic coefficient in $X$. Indeed, the next monic product
doubles its cubic coefficient to give the coefficient at degree seven,
and the final monic product doubles that again at degree fifteen.
All older terms have too low degree to contribute at each of these
orders. The two normalized quadratic operands therefore have the form
$X^2\pm bX+c_\pm$. The span after gate two is

$$
 S=\operatorname{span}(1,X,X^2,X^4).
$$

The third normalized operands have the form
$X^4+(A/2\pm s)X^2+(B/2\pm t)X+k_\pm$. Dropping the two constants
changes their product by an element of $S$. Thus the span after gate
three is $S+\mathbb R N$, where

$$
 N=\big(X^4+(A/2+s)X^2+(B/2+t)X\big)
   \big(X^4+(A/2-s)X^2+(B/2-t)X\big).
$$

The fourth normalized operands can be written $N+U\pm(D+d)$ with
$U\in S$ and

$$
 D=eX^4+(F+eA/2)X^2+(G+eB/2)X .
$$

In these coordinates the output is
$p/\lambda=(N+U)^2-(D+d)^2+cN+P_*$ with $P_*\in S$. Put

$$
 \begin{aligned}
 H&=N+U+c/2-e^2/2,\\
 Q&=P_*-2dD-d^2-cU-c^2/4+e^4/4,\\
 R&=e^2H-D^2+Q .
 \end{aligned}
$$

Then $p/\lambda=H^2+R$, with $H$ monic of degree eight, $[X^7]H=0$
and $\deg R\le6$. Write $h_j=[X^j]H$ and $r_j=[X^j]R$.

The output itself determines these coefficients continuously wherever
$\lambda\ne0$. In fact for any such polynomial one first recovers
$H$ by matching the coefficients at degrees 15 down to 8 of $p/\lambda$
with its monic square. Each equation is linear with coefficient two in
the next unknown. Subtraction leaves a remainder of degree at most seven.
The condition $r_7=0$ holds on all of $L$ where $\lambda\ne0$ by continuity.

Expanding gives $h_6=A$, $h_5=B$, and the following four coordinates
contain the whole remaining constraint.

$$
 \begin{aligned}
 \alpha&=h_3-AB/2=-2st,\\
 v&=r_6=-2eF,\qquad w=r_5=-2eG,\\
 z&=r_3-(Aw+Bv)/2=\alpha e^2-2FG.
 \end{aligned} \tag{1}
$$

In particular these are coordinates of the original raw map. To see
this explicitly, the twelve other output coordinates are

$$
 \lambda,\ a,\ A,\ B,\ h_4,h_2,h_1,h_0,\ r_4,r_2,r_1,r_0.
$$

They are free subject only to $\lambda\ne0$. Use them on the source
together with $(s,t,e,F,G)$ and retain the following passive data.

* The eight nonzero operand leading coefficients.
* The two constants of each of the first three pairs of normalized
  operands, the quadratic parameter $b$, the constant $d$ and the
  readout parameter $c$.

Given these data, first recover $N,D$, then the four entries of $U$
from the specified entries of $H$, then $Q$ and $P_*$ from the specified
entries of $R$. Use $X$ plus the two retained first-gate constants
for the normalized linear operands. Restore each leading coefficient
and express each operand and finally the readout in the preceding
register basis. The register degrees are distinct, so these changes of
basis are triangular with nonzero pivots. This construction and its
inverse are continuous. It gives a product chart on the entire open
source $\lambda\ne0$, with 34 active coordinates. In the output chart
$r_7=0$ the map simply passes through the twelve free entries and
applies (1) to the other five source variables.

## 2. The open part of the chart

For $\lambda\ne0$ the exact condition for openness is

$$
                 e\ne0,\qquad (\alpha,vw)\ne(0,0). \tag{2}
$$

First, for $e\ne0$, fixing the sign of $e$ reduces the last three
equations of (1) to a single equation for $y=e^2>0$.

$$
 \alpha y^2-zy-vw/2=0,\qquad F=-v/(2e),\qquad G=-w/(2e). \tag{3}
$$

Also
$\Delta=z^2+2\alpha vw=(\alpha e^2+2FG)^2\ge0$
on the image, hence $\Delta\ge0$ on $L$ in this chart.

At any source point satisfying (2), nearby values in $L$ have a
continuous choice of positive root through the given $y$. If
$\alpha\ne0$ choose the sign in

$$
 y'=\frac{z'\pm\sqrt{\Delta'}}{2\alpha'}
$$

that returns $y$ at the base point. This works at a double root as
well. If $\alpha=0$, then $vw\ne0$ and $z\ne0$. The formula

$$
 y'=-\frac{v'w'}{z'+\operatorname{sgn}(z)\sqrt{\Delta'}}
$$

solves the same equation with denominator tending to $2z$. In either
case keep the sign of $e$ and use (3). To lift $\alpha'=-2s't'$ near
the given $(s,t)$, hold a nonzero factor fixed if possible. At
$s=t=0$ use

$$
 s'=\sqrt{|\alpha'|/2},\qquad t'=-\operatorname{sgn}(\alpha')s'.
$$

Together with the free coordinates and unchanged passive data these
form a continuous local right inverse through the chosen source point.
In particular the point belongs to $O$.

For necessity keep the twelve free coordinates fixed. In each of the
following cases there are attainable outputs tending to the given
one with no lifts in some neighborhood of its source point.

* Suppose $e\ne0$ and $\alpha=vw=0$. Then $z=0$. By symmetry assume
  $w=0$. Choose $\alpha_n\ne0$ tending to zero, $v_n\ne0$ tending to
  $v$, $w_n=0$, and $z_n=\alpha_n y_*$ for a fixed $y_*>0$ different
  from $e^2$. Equation (3) realizes the values, and every lift must
  have $e_n^2=y_*$ because $v_n\ne0$.
* Suppose $e=0$ and $z=0$. Choose any nonzero $\alpha_n\to\alpha$,
  set $v_n=1/n$, $w_n=0$, $z_n=\alpha_n/n^4$. Again (3) gives lifts,
  but every lift has $e_n^2=1/n^4$ and $|F_n|=n/2$.
* Suppose $e=0$ and $z\ne0$. Then $FG\ne0$. Use (1) with the same
  $s,t$, with $e_n=1/n$ and with $(F_*,G_*)=(2F,G/2)$. The outputs
  converge to the given one. Every lift has $(F_n,G_n)$ on the line
  through $(F_*,G_*)$, which misses $(F,G)$.

This proves (2) including all degeneracies with $\lambda\ne0$.

## 3. Missing outputs at the degree boundary

Every attainable $p$ with $\lambda=0$ has degree at most twelve.
We show that every polynomial of degree at most twelve is in the
closure of $L\setminus f(P)$. Such a point cannot be an interior
point of the image relative to $L$, ruling out pointwise openness
at every one of its lifts.

By an arbitrarily small perturbation we can assume $[x^{12}]p\ne0$.
Write $\sigma=\operatorname{sgn}([x^{12}]p)$ and match the top seven
coefficients successively to obtain

$$
 \sigma p=J^2+K,\qquad \deg J=6,\quad \deg K\le5.
$$

The positive square root of the leading coefficient starts this
triangular calculation. We may also assume $k=[x^5]K\ne0$ by perturbing
$[x^5]p$, which leaves $J$ unchanged.

Fix a small nonzero $b_*$ of the same sign as $k$. Consider
$\varepsilon>0$ tending to zero in

$$
 p_\varepsilon=\sigma\big((\varepsilon x^8+b_*x^7+J)^2+K\big).
$$

Here $\lambda=\sigma\varepsilon^2$, $a=b_*/(8\varepsilon)$,
$X=x+a$ and the recovered $H,R$ in the centered variable are

$$
 H=(X-a)^8+8a(X-a)^7+J(X-a)/\varepsilon,\qquad
 R=K(X-a)/\varepsilon^2 .
$$

The first two terms of $H$ give the leading powers in
$A,B,h_3$. Indeed $1/\varepsilon=8a/b_*$, so the contribution from
$J$ at degree $j\le6$ is $O(|a|^{7-j})$. Expanding the binomials gives

$$
 \begin{aligned}
 A&\sim -28a^2,& B&\sim112a^3,& h_3&\sim224a^5,\\
 \alpha&\sim1792a^5,& v&=0,& w&=k/\varepsilon^2,\\
 z&=r_3-Aw/2\sim 24a^2 k/\varepsilon^2 .
 \end{aligned}
$$

In the last line the two leading contributions have coefficients
10 and 14. Hence $\alpha$ and $z$ have equal nonzero sign for all
sufficiently small $\varepsilon$. Taking $y=z/\alpha$ in (3) and
solving $\alpha=-2st$ proves that $p_\varepsilon$ is attainable.
The limit for fixed $b_*$ is

$$
               \sigma\big((b_*x^7+J)^2+K\big).
$$

It belongs to $L$ and has degree fourteen, which no four-gate
computation attains. Sending $b_*$ to zero from its prescribed side
proves the required approximation.

## 4. Components and sign approximation

Sections 2 and 3 give a relatively open description of $O$ in $P$.
Therefore $O=R_f$, and $f|_O$ is open into $L$. Any subset on which
$f$ is open into $L$ lies in $O$, so $M_f=O$ too.

Fix the eight signs of the operand leading coefficients and the
signs of $\lambda$ and $e$. All remaining factors in the chart are
Euclidean spaces or open half-lines, except for the condition on
$(s,t,F,G)$, which becomes

$$
       (st\ne0)\quad\text{or}\quad(FG\ne0).
$$

This set is path connected. Perturb the zero coordinates to nonzero
values while retaining an already nonzero pair. From there move the
coordinates to $1$ one at a time, so at most one vanishes along each
segment. Every sign list therefore specifies exactly one component.
The ten signs are continuous and nonzero on $O$, and all sign lists
occur, giving the claimed count.

The last displayed set is dense in $\mathbb R^4$. We may also perturb
$e=0$ to either sign. At nonzero $e$, changing
$(e,F,G)$ to $(-e,-F,-G)$ preserves (1), while all eight operand
scales are passive. Thus for each fixed sign of $\lambda$ every
component with that sign has the entire corresponding closed output
$B_\pm$. For example $x^{16}\in B_+\setminus B_-$ and
$-x^{16}\in B_-\setminus B_+$.
Their union is $L$, since $\lambda$ is a nonzero polynomial in the raw
coefficients and its nonvanishing locus is dense in $P$.

Finally $p(x)\mapsto-p(-x)$ preserves feasibility by negating the input
and the readout. It exchanges $B_+$ and $B_-$, and it preserves
$\mathcal E_\delta$ for every gap simultaneously. The error functional
is continuous in the coefficients. Taking the infimum over any one
component therefore gives the infimum over its closed output, which
equals the infimum over $B_+\cup B_-=L$. This is exactly
$E(4,\delta)$ in the [original model](../SignBudget/Lean/SignBudget/Model.lean).

There is also a simultaneous approximation statement for a whole error
curve. Given $p\in L$, any component $C$ and any $\eta>0$, choose
$q\in\{p(x),-p(-x)\}$ in $\overline{f(C)}$. Coefficient convergence
implies uniform convergence on $[-1,1]$. Thus one $\theta\in C$ satisfies

$$
 \sup_{0<\delta<1}
 |\mathcal E_\delta(f(\theta))-\mathcal E_\delta(p)|
 \le \|f(\theta)-q\|_{\infty,[-1,1]} < \eta .
$$

The symmetry of the sign target is essential to this conclusion. For
instance the two closed outputs have different distances to $x^{16}$
in every norm. [The general argument](GENERAL.md) extends the
equality of sign infima to all budgets. A complete classification of
the open loci and the number of components at higher budgets remains
a separate question.


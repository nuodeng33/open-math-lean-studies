# One scalar distinguishes genuine joint programs across three budgets

Take (1), (6), (7) of [DOUBLE-C-TRANSFER](DOUBLE-C-TRANSFER.md). Use a real **ordered**
pair before quotienting, so both positions exist over the reals.
Write $Z_1,Z_2$ for the two complete degree-32 targets, $Y(t)$
for the degree-44 target and $N(t)$ for the degree-56 target.
Below, admissible inverse lists mean

* **all three** A, B, C at 32,
* the full dominant family at 44,
* history 39 at 56.

At each node the label of an inverse is the coefficient
$u=H_6$ of its centered monic octic. It depends only on the
octic pivot space, since adding earlier readouts does not
affect row 6. Forget the usual exchanges of factors and
marks. We call the resulting geometric inverses sheets. A
true label requires a genuine real program, not merely a real
point on the quotient of a program chart by its exchanges.

## 1. Statement

Take any finite list of nodes from
$$
              Z_1,\quad Z_2,\quad Y(t_i),\quad N(t_i).
$$
Use distinct independent indeterminates at the different times.
Both upper nodes at the same time are allowed. Do not repeat
a node. Work off a proper algebraic subset of the common
parameter space, including the ordinary guards of the individual
maps. For two or more nodes the following hold.

1. Any two geometric label lists have precisely one common
   value. It is the $u$ of the defining data. Each occurrence
   is simple and identifies the entire chosen unlabelled program
   at its node.
2. On the real locus, if $K_1,K_2>0$ the true lists have
   this common label. Otherwise **every two true lists are
   disjoint**, even when each node has other true inverses.
   Incidence in a closure of true labelled graphs has the
   same answer at ordinary points.
3. In particular one can test a joint condition with just
   **two scalar spectra at 32**, or with just **two at 44
   at independently variable times**. The former comparison
   includes arbitrarily chosen A and B responses. The latter
   uses no degree-32 inverses.

The exception is algebraic in the **incident data**, not in
unrelated pairs of targets. None of these conclusions requires
a unique inverse at a single output. The two wrong-sign
examples with only one negative and the example with both
negative in [DOUBLE-C-TRANSFER §5](DOUBLE-C-TRANSFER.md) apply to this theorem on
relatively open sets. In each example even the four entire
curves have pointwise true regular programs. Those programs
cannot supply a common true scalar for a generic indicated pair.

## 2. Two off-diagonal differential tests

All derivatives in this section are on ordinary geometric
inverse germs over **one** target. Write $u_i$ for the label
on sheet $i$, and $H_j$ for an octic on sheet $j$. At 44 put
$Q_j=G_j^2$ and at 56 put $Q_j=D_jG_j^2$ in the notation of
[DOUBLE-C-TRANSFER §4](DOUBLE-C-TRANSFER.md). Here $G_j$ is the actual normalized
degree-20 operand after absorbing the free high readouts,
and $D_j$ is the actual monic twelve after absorbing the
coefficient of the degree-44 product. These quantities are
unchanged by the forgotten exchanges. Indeed the two product
classes determine their divided difference, the old shifts are
fixed in the normalized factors, and the upper readout change
is triangular. In the original coordinates of [CUBIC-LINE §1](CUBIC-LINE.md),
at 56 this gives
$$
 G_j=G_0+z_{41},\qquad D_j=T+J+z_{53}.
$$
The term $z_{41}$ comes from the coefficient of $A$ in $P$,
and $z_{53}$ from that of $Z$ in the last readout.

For distinct sheets $i,j$ over a general target we have
$$
 \begin{array}{ll}
 d u_i(H_j)\ne0
     & n=32\text{ with }j\text{ of type C, or }n=44,56,\\
 d u_i(Q_j)\ne0 & n=44,56 .
 \end{array}                                                     \tag{1}
$$
For $n=32$, sheet $i$ can be of any of the three types.
On the diagonal the derivatives vanish by changing the old
readout at $H$ or the coefficient of $G$ in the degree-24
operand. For $H$ at 56 use the last free readout.

Here are the ingredients for a proof.

* Different sheets have different $u$ by [READOUT-MOMENTS §4](READOUT-MOMENTS.md)
  and [INVERSE-JET](INVERSE-JET.md). The geometric groups on single-target
  sheets are the independent symmetric groups at
  [32](../degree32/function-field-abc/JOINT-MONODROMY-15/README.md)
  and the full symmetric groups at [44](TERMINAL-MONODROMY-44.md)
  and [39](FOLD-39.md). Free final coordinates in
  $E=\langle 1,X,X^2,X^4\rangle$ have no effect on $u$ or
  on the groups.
* For each sheet $i$, $d u_i(X^3)\ne0$ generically. At 32
  suppose otherwise. Apply the cubic derivative to the monic
  minimal polynomial of $u_i$ over the generic target field.
  The resulting polynomial in the label has smaller degree
  and still kills $u_i$. Thus the coefficients of the minimal
  polynomial are independent of the cubic slot. After algebraic
  closure of the frozen field, the cubic-line group would fix
  $u_i$. This contradicts (2) of the joint group theorem at
  32. The even-flip constraint in A still projects onto its
  full symmetric group, and each family has at least two
  distinct labels.
  At 44 and 56 take a regular solution over $X^n+X^3$
  with nonzero $u$ as below. Dilation by $s$ multiplies
  the cubic coefficient by $s^{n-3}$ and $u$ by $s^2$,
  so $d u_i(X^3)=2u_i/(n-3)$ there. Transitivity gives
  the generic assertion.
* At 32 any four different C sheets have independent
  octics modulo $E$, by [READOUT-MOMENTS §§1,3](READOUT-MOMENTS.md).
  Indeed the four entries $1,u,v,w$ are an invertible
  linear transformation of $1,u,v,uv$ at fixed target.
  At 44 and 56 the same independence follows directly from
  the axis orbit. Over $X^n+X^3$ rotate one regular solution
  by all $(n-3)$-rd roots of unity $\zeta$. The labels
  $\zeta^2 u$ are distinct since $n-3$ is odd.
  The rows $1,\zeta^2 u,\zeta^3 v,\zeta^5 w$ have
  rank four over the whole orbit by polynomial root counting
  when $uvw\ne0$. Some four-column minor stays nonzero on
  nearby general targets by local continuation, hence every
  four-column minor is nonzero at the geometric generic
  point by symmetry. In all three cases at least four
  eligible sheets remain after deleting one. At 32 use the
  29 rotations of a C solution in [READOUT-RIGIDITY §2](READOUT-RIGIDITY.md).

If the first expression in (1) vanished identically for any
eligible off-diagonal pair, the group fixing $i$ would carry
$j$ to all eligible sheets other than $i$. The span of their
octics modulo $E$ contains $X^3$. This contradicts the second
ingredient.

For the second expression, symmetry would give the vanishing
for every ordered pair of distinct sheets. Specialize to the
rotations of the same regular solution, holding the initial
sheet $i$ fixed. This specialization is legitimate even if
other sheets escape at the axis. The identities would hold
for the locally continued distinct germs on nearby general
targets, hence at the axis by continuity. The vanishing would
then give
$$
 \sum_{k=0}^{n-4} (Q_i)_k\,d u_i(X^k)\,\zeta^{n-4-k}=0
                \quad(\zeta^{n-3}=1,\ \zeta\ne 1).
$$
The terms with $k=0,1,2,4$ vanish by the free readout. The
polynomial therefore has degree at most $n-7$, and has
$n-4$ different roots. Its leading coefficient is
$(Q_i)_3\,2u_i/(n-3)\ne0$, a contradiction.

The dyadic box calculation [label_axes.py](label_axes.py) repeats the regular
point proof and checks strict lower bounds $1/8$ for each of
$u,v,w,(Q_i)_3$ and the positive squared spacing in the
coordinates of CUBIC-LINE. See [label-axes-replay.txt](label-axes-replay.txt), which
also reruns [readout_axes.py](readout_axes.py). The off-diagonal identities
are conclusions over the generic target. There is no claim
that all rotation pairs pass the nonvanishing test at the axis.

## 3. Separating two different nodes

Each individual map of the common parameters to a node is
dominant by [DOUBLE-C-TRANSFER](DOUBLE-C-TRANSFER.md). Suppose on some component
dominating the source that two sheets at two different nodes
have the same label. We can work in a common algebraic closure
of the source field. Derivations extend uniquely in characteristic
zero. Differentiating while one of the two outputs is fixed
gives zero for the derivative of the label at the moving output.
The following variations are in the actual source coordinates.

* For the pair $Z_1,Z_2$ increase the constant in $P_1$
  by $s$ and subtract $s(D_1-H)$ from $w_1$. Only the first
  target moves, by $sH$. By (1) its matching sheet is the
  original C sheet.
* For a lower and an upper node vary the time of the upper
  node. Its derivative is exactly $Q$ for the original sheet.
  The same works for two upper nodes at independently variable
  times.
* For $Y(t),N(t)$ at the very same time vary $b_2$ in
  (6) of DOUBLE-C-TRANSFER, keeping all the other coordinates
  there fixed. The first target stays fixed and $N$ has
  derivative $h^2\kappa^4 H$. The nonzero factor suffices
  for (1).

In each case the moving sheet must be the defining one, then
so must the fixed sheet by single-target separation. Crucially
(1) is a statement in a splitting field over a **single**
target. After differentiating, the nonvanishing to be used
involves only that field and a nonzero multiplier. We do not
move a sheet by an automorphism assumed to fix the other target
or the common parameters. No linear disjointness across budgets
is used.

There are finitely many comparisons. Remove the proper algebraic
exceptional sets by shrinking to the finite unramified open
charts and taking products over all undesired comparisons.
This gives the asserted open over the original common source.
One may also recover the common label rationally as the root
of the linear gcd of the two monic unlabelled label polynomials,
multiplying the three lists at 32. This is a uniqueness statement,
not a proposal to compute their full eliminants.

The true condition on the primary sheet at each $Z_i$ is
$K_i>0$. At either upper node the two distinct marked positions
are real from the ordered real data. The squared spacing used
in [CUBIC-LINE §1](CUBIC-LINE.md) is $\tau^2/16$, one quarter of the
$\kappa=\tau^2/4$ of DOUBLE-C-TRANSFER. Both exchanges of
inputs must admit real lifts, exactly $K_1,K_2>0$. All true
tests are unchanged on small real neighborhoods of ordinary
points of the maps, since a finite étale cover there splits
analytically into finitely many sheets and the ordered lifts
are also unramified. This proves the true assertion, including
the closure claim. We use a smaller ordinary set where all
inverse data are finite, all guards are valid, and exceptional
charts are absent. Such a set exists by generic finiteness,
by removing the images of the exceptional source loci and the
thin output sets in the stated histories.

## 4. A quantitative comparison with freely chosen responses

Use the chart lists specified in §1, even for approximation
at a node. Work in centered monic coordinates for the probes,
with their ordinary Euclidean metric. For a genuine program
$a$ write $\Phi(a)$ for the target and set
$$
                 l(a)=[1:u(a)]\in\mathbb{RP}^1 .
$$
Use chordal distance on projective lines (the operator norm
of the difference of the two rank-one orthogonal projectors).
Take all ordinary genuine programs, then close their graphs
in target times compact label space. Denote these graphs by
$\mathcal G_n$. This convention allows unbounded labels and
unbounded parameters. Define
$$
 L_n(x,p)=\operatorname{dist}_\infty((x,p),\mathcal G_n),\qquad
 B(x,y)=\min_p\max\{L_n(x,p),L_{n'}(y,p)\}.                         \tag{2}
$$
The metric on pairs is the maximum of the two component
metrics. Each response can change every circuit parameter and
even the target. The label $p$ is a common trial point and
need not be attained by either response. Each minimum exists
by compactness. For an ordinary incident pair of §1 put

* $\delta$ equal to the minimum complex chordal distance
  between cross-list labels excluding the one matching pair,
  using all geometric sheets, true or otherwise,
* $R\le1$ a positive radius with both closed probe balls
  contained in their individual ordinary open sets,
* $M$ a common upper bound on the speeds of **all** geometric
  label branches there for unit target speed.

These constants require no receiving distances or true spectra.
One may use half the capped distance to the individual algebraic
exceptions, then bound the speeds by implicit differentiation
on the closed balls. The coverings split there since the balls
are simply connected. One may equivalently use squarefree label
polynomials and bound $|\partial_x f|/|\partial_u f|$ on
their root sets. The line projection does not increase this
Euclidean speed. In particular the constants are finite and
$\delta>0$.
Set
$$
                    r(x,y)=\min\{R,\delta/(2+2M)\}.                \tag{3}
$$
Then $B(x,y)=0$ in the true chamber and $B(x,y)\ge r(x,y)$
in every other chamber. Indeed any two responses below this
threshold continue back to true sheets at the probe centers.
Their center labels are strictly closer than $\delta$ by the
triangle inequality. They must be the common pair. The same
proof works with limits by using strict inequalities and
approximating first.

Let $P$ be any one output $Z_i,Y(t),N(t)$ of the construction,
and $K_P$ respectively the C, dominant seven, or 39 cone
closure in full coefficient space. Let $x,y$ be any two
different probes from §1, including a fresh independent time
when needed. Use ordinary real formal data, with **no**
sign restrictions on $K_i$. Then for every target $f$,
$$
 \operatorname{dist}(f,K_P)=
 \inf\left\{\|f-aP(X+b)\|+\|aP(X+b)\|
                       \frac{B(x,y)}{r(x,y)}\right\},               \tag{4}
$$
where the infimum includes all ordinary data, times,
$a\ne0$ and $b\in\mathbb R$. For a wrong sign the expression
is at least $\|f\|$, sufficient since $0\in K_P$. For true signs
its penalty vanishes. The true sign locus used in the infimum
gives a dense subset of the stated cone after scaling and
translation. At 32 one can adjoin a freely chosen second true
suffix. At 44 one can adjoin the twelve free controls. At 56
use the inverse construction in DOUBLE-C-TRANSFER. In each
case the extra ordinary exclusions remove only proper
algebraic sets in the real parameter space with strict signs,
so every true output is still a limit. This proves (4).
No boundedness of optimizing parameters or of $1/r$ at
exceptional probes is needed.

Thus (4) transfers from two 32 probes to 44, or from two
44 probes to 32 and to 56. Taking the maximum over the full
unit sphere bounds the corresponding original [worst error](WORST-ERROR.md)
from above. At 32 the receiving list here is only C. At
56 it is only 39. For a positive value at 44 thin histories
can also matter. In particular (4) does **not** reduce an
eight-product negative result to history 39.

## 5. Remaining comparison

In (2) allowing separate trial labels makes the cost just
the larger ordinary scalar probe error in the chosen charts.
On the open families in §1 this independent cost is zero
while (2) has a positive lower bound locally. This rules out
any estimate replacing $B$ by a positive power of those two
independent errors **on each presentation**. The infimum in
(4) permits changing the entire presentation. Its behavior
under this change remains the issue for the three unlabelled
worst-error implications.

# A three-probe comparison for the entire degree-56 error

The roles of the dominant histories in this argument are as follows.

* The seven endings 38 through 44 have the same six-product
  format as the degree-44 problem. Replace **both** middle
  products by weak directions and apply one scalar motion
  test at degree 44. The seventh gate used for this test
  need not be executed in the degree-56 program.
* The remaining fourteen horizontal and eleven tilted histories
  restrict where this test is necessary. They can win without
  having any degree-44 pivot, and are allowed to do so.

No search for a true seventh or eighth product is built into the
definition of the weak trials. In fact [WEAK-SIXTH-56](WEAK-SIXTH-56.md) shows
that every target has two unrestricted real analytic families
of weak presentations already with ending 39.

## 1. The tested plane and its two final products

Take the data of [SECOND-JET §1](SECOND-JET.md), including $Y=FG+w$ and its
ordinary scalar guards. Write
$$
              W=V+\langle F,G\rangle .
$$
This space has pivots $0,1,2,4,8,12,20,24$ whether or not
the two additional directions come from real products.
Use two final products as in [SEVEN-ENDINGS §1](SEVEN-ENDINGS.md), in any of
the seven formats below.
$$
 \begin{array}{c|rrrrrrr}
          j&38&39&40&41&42&43&44\\ \hline
   \text{first}&24+24&24+20&24+12&24+8&20+12&24+4&20+8\\
   \text{last}&48+8&44+12&36+20&32+24&32+24&28+28&28+28 .
 \end{array}
$$
Use all monic operands of the displayed degrees in the current
space. At each step these are read off in the pivot basis,
including the product just made for the second step. Add any
old readout after the last step. Denote the final monic output
by $N_\theta$. All old and new pivots are centered and
all operands used in this table have their next coefficient
zero. The construction is polynomial in the weak coordinates
and the additional scalar choices.

Write $x=(h,B)$ for the entries $N_5,\ldots,N_{54},N_3$.
Let $P_\theta$ denote these entries of $N_\theta$, and let $M$
be the closed base set in these coordinates of the seven
**true** histories. All seven have the free horizontal quartic.
We measure distances in these normalized coordinates first.
The other fourteen horizontal families give a closed base set
$H_0$, and $L$ denotes the full tilted part of
[QUARTIC-COMPETITION §1](QUARTIC-COMPETITION.md).

The true matched subset of the trials is dense in $M$ after
projection. Indeed the first six spaces of every general true
program in the table give genuine $F,G$ in the standard form by
[EIGHT-FLAGS §5](EIGHT-FLAGS.md). The probes can take independent shifts
of the representatives by $V$, a free multiple of $G$ in $F$,
and arbitrary $w\in V$. Their map to $Y$ is dominant on
the true parameter space by [CUBIC-LINE](CUBIC-LINE.md). Shrinking to its
ordinary locus still allows approximation of every true
program by true parameters, since the suffix parameters are
free and proper algebraic exclusions have empty interior there.
These perturbations may also change the entire prefix.
Conversely the projected weak trials are dense on the whole
base by the two free quartic parameters in WEAK-SIXTH-56
and the ability to approximate in the weak parameters before
requiring $Y$ ordinary. For this statement any fixed choice
of $w$ can be perturbed along with $F,G,V$.
It is important that the ordinary projection be dominant on the
full weak source, which already follows from its true subfamily.

## 2. An exact penalty using lower probes

Let $O$ be the ordinary **raw** target open at degree 44. Require
a nonzero leading coefficient and the conditions of SECOND-JET
after normalization. Remove also the closures of the thin
supplementary images. These exclusions can be made invariant
under monic centering by the product with the two normalization
parameters. Set
$$
   \mu(Y)=\frac{\operatorname{dist}(Y,\Pi_{44}\setminus O)}{\|Y\|},
   \qquad R_\theta=2+\|\theta\|+|h_V|^{-1}+\mu(Y)^{-1}.
$$
Here $h_V=\operatorname{res}(H/L_4)$ for the trial quartic
$L_4$ (called $L$ in SECOND-JET). Include all trial coordinates
in $\theta$. Since $Y$ is monic, its unnormalized ordinary
distance is at least $\mu(Y)$.

Let $q(\theta)=\min(1,\Delta)$ for the three-probe cost
(7) of SECOND-JET on nonempty true lists. Use two extensions
$q_0,q_1$ assigning respectively 0 and 1 to an empty list.
These functions use scalar seven-product competitors that
can change their parameters and even their approximating
targets independently at all three probes.

There are a constant $C\ge1$ and a positive integer $b$ depending only on the given charts
and guards for which the weight $\omega=C R_\theta^b$ gives
$$
      \operatorname{dist}(x,M)=
          \inf_\theta(\|x-P_\theta\|+\omega q_1(\theta)).           \tag{1}
$$
Indeed on a nonempty list with cost below the cap, (8) of
SECOND-JET supplies a genuine seven-product inverse close
to the trial $H,L_4,F,G,w$ with error at most polynomial in
$R_\theta$ times $q$. Its first six spaces are genuine.
Keeping all coefficient choices in the last two gates and
using the corresponding new pivots gives a true eight-product
output. The pivot degrees do not change and the polynomial
evaluation is Lipschitz on bounded sets with polynomial cost.
For a capped or empty list compare instead to any one fixed
genuine output in $M$, using the polynomial bound on
$\|P_\theta\|$. This proves the lower bound on the infimum.
For the reverse inequality take limits of true trials from §1
with zero cost. All constants are chosen before the comparison
of the worst errors. In particular they require no ratio of
those errors.

## 3. A comparison inequality without the nonempty-list condition

Keep the compact base box $\mathcal B$ and tilted error
$e_L$ of QUARTIC-COMPETITION. Define
$$
 \begin{split}
       e_0(x)&=\min\{e_L(x),\operatorname{dist}(x,H_0)\},\\
       g_t(x)&=\inf_{\theta:\ \mu(Y)>t}
                \left(\|x-P_\theta\|+\omega q_0(\theta)\right),\\
       \Gamma&=\max_{x\in\mathcal B}\min\{e_0(x),g_0(x)\}.
 \end{split}                                                       \tag{2}
$$
This uses the weak trials at all seven endings. No test of
physical membership in the seven mixed histories occurs in
$g_t$. The other families can be used separately, with
the interval test for $e_L$. In particular only $x$ with
$e_0(x)>0$ need any scalar probe work for the zero test.

For the two original worst errors there are constants
$C',\alpha>0$ such that
$$
    \boxed{\quad
      \mathcal E_8^{53/2}\le C'(\Gamma+\mathcal E_7^\alpha),
                      \qquad \Gamma\le C'\mathcal E_8 .\quad}      \tag{3}
$$
To see this, let
$$
         J=\max_{x\in\mathcal B}
                 \min\{e_0(x),\operatorname{dist}(x,M)\}.
$$
This is exactly $J$ of QUARTIC-COMPETITION. By (1)
we have $\Gamma\le J$. For $t>\mathcal E_7$ every eligible
trial in $g_t$ has a nonempty true list. Indeed a genuine
approximation of the raw $Y$ lies within its ordinary ball.
On the segment back to the center the true lift persists
by finite ordinary continuation with real ordered labels.
Thus $g_t(x)\ge\operatorname{dist}(x,M)$.

For all sufficiently small $t>0$ these functions are finite,
since there is a fixed trial with positive ordinary margin.
All $g_t$ are 1-Lipschitz in $x$ and decrease to $g_0$
as $t\downarrow0$. The pointwise convergence follows from
the increasing union of trial sets. A finite net on the
compact box gives uniform convergence. The entire construction
is semialgebraic, including (7) of SECOND-JET by the limit
definition or its derivative expression. The maximum of
$g_t-g_0$ is therefore $O(t^\alpha)$ for some positive
$\alpha$. For example a nonzero polynomial relation on that
graph, after removal of any common power of $t$, has nonzero
constant-in-$t$ polynomial $P_0(u)$. At $u\to0$ its first
nonzero term bounds $|P_0(u)|$ from below by $c u^m$ while
the other terms in the relation are $O(t)$. The identically
zero case needs no bound. This argument uses $g_t$ alone.

Taking $t$ down to $\mathcal E_7$ in the small-error range
now gives $J\le\Gamma+C\mathcal E_7^\alpha$. Larger errors
use the unit bound on $\mathcal E_8$. Apply (2) of
QUARTIC-COMPETITION to conclude (3). Infima were taken over
the entire weak list with no fixed bound on $R_\theta$.

## 4. What a violation of local propagation requires

If $\mathcal E_7=0$ and $\mathcal E_8>0$, then some base
point has a neighborhood of radius at least
$r=c\mathcal E_8^{53/2}$ where **all** of the following hold,
after decreasing the universal $c>0$.

1. The fourteen horizontal families outside the table miss
   by at least $2r$ in reduced distance.
2. For the eleven tilted families, the interval graph at
   tolerance $2r$ still fails to connect its two ends.
3. All seven mixed endings have the following simultaneous
   lower bound. At **every** ordinary weak trial approximating
   the base within $r$, the maximum in (7) of SECOND-JET is
   at least $r/(C R_\theta^b)$. In particular the three
   genuine scalar competitors can change at every direction,
   tolerance and probe without making the directional test
   uniformly smaller.

Indeed use a point attaining $J$, its lower bound and the
1-Lipschitz estimates. They remain valid in a ball in the
ambient base even if the chosen point was on the box boundary.
For item 3 apply (1) and use the nonempty lists supplied by
$\mathcal E_7=0$. There are such weak trials in every
neighborhood by §1, even without that assumption.

For an unconditional comparison in the requested direction one
still needs control of the deficit $\Gamma$ from (2). For example,
it would suffice to show that on a dense set with $e_0>0$
one can find trials with arbitrarily small combined residual
and weighted $q_0$. The universal weak representation and the
two-derivative test do not establish this. If the sending
error is zero, dropping the common response cost from (2)
would simply make the weak trials sufficient everywhere.

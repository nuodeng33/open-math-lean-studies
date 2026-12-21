# Separating real costs for any finite family of fixed divisions

Use [typical costs](TYPICAL-COST.md) and [regularity](AFFINE-GAPS.md).
All divisors below are fixed, real and monic. The dividend $N$ has
degree $n=56$. Test $N$ at eight gates, all $\pi_D N$ at seven for
a finite list of distinct twelves $D$, and all $\pi_B N$ at six
for a finite list of distinct degree-24 polynomials $B$. Either list
can be empty. Here $\pi$ denotes Euclidean quotient. This includes
all the two-step tests for which the product of the two divisors is
listed. Duplicates give identical targets and are counted once.

The results also hold with $n=44$ and only the list of twelves giving
degree-32 quotients tested at six. No part uses a prediction of the
answer to local convexity.

## 1. One gap, a group of gaps, or a cut inside the group

Focus on one nonempty list of quotients of degree $r$ (32 or 44).
Put $d=n-r$. Write a divisor as $D=X^d+\sum_{i=1}^d d_i X^{d-i}$.
For $0\le k\le d$ group this list by agreement of $d_1,\ldots,d_k$.
Here are the precise real consequences.

* Choose any one group. For the existence of a nonempty open set
  of dividends with exactly this group of tests in true open gaps
  and **every other test regular**, the necessary and sufficient
  condition is that the gap at degree $r$ be nonempty. One may
  prescribe the same nonempty connected gap component for the
  selected group. This includes a singleton test ($k=d$) and the
  whole list ($k=0$).
* For $k<d$ the same assertion holds for any nonempty initial or
  final segment of that group ordered by $d_{k+1}$, without
  separating ties. In this assertion the component is free.
* For a singleton, each individual real target at that test can
  be moved by free affine changes in its own minimum cost component
  to have all other tests regular. This assertion about a target
  does not need a gap. It applies also to the dividend as the
  distinguished test.

Here regularity gives actual real programs. After shrinking the open
sets, every regular test has minimum cost exactly its indicated
budget. Every test in a gap costs exactly one more. Indeed each test
is a surjective open linear projection in unnormalized coefficients.
Avoid the finitely many pullbacks of the nowhere dense lower-cost
closures as in [AFFINE-GAPS §2](AFFINE-GAPS.md). The constructions
below use monic targets. A free nonzero output scaling restores the
full-dimensional statements and either sign of leading coefficient.

In particular the A-sign identity for divisors agreeing through
drop 21 in [QUOTIENT-TOWER](QUOTIENT-TOWER.md) does not prevent
separation of actual typical costs, even for divisors differing only
in the constant term. If the six-gate gap exists, all other listed
degree-32 quotients can have **simultaneous regular A, B and C**
programs while the selected one has no approximating sequence
at six gates.

## 2. A transition along real translations and dilations

Take a centered monic $P$ of degree $r$, a reference divisor $D_0$
in the group, $t>0$, and $1\le s=o(t)$. Set
$$
 P_{s,t}(X)=s^r P((X+t)/s),\qquad N=D_0 P_{s,t}+R,\quad \deg R<d. \tag{1}
$$
For another divisor $D$ of the same degree write
$$
 D_0/D=1+\delta X^{-l}+O(X^{-l-1}),\quad
             1\le l\le d,\quad \delta=d_{0,l}-d_l\ne0 .
$$
Let $c=\delta/r$ if $l=1$, and zero otherwise. The quotient
$Q_D=\pi_D N$ has next coefficient $rt+rc$. Its centered form is
$$
 U_D(X)=Q_D(X-t-c)
       =\left[(D_0/D)(X-t-c)\ s^r P((X-c)/s)\right]_+ ,             \tag{2}
$$
by taking the polynomial part at infinity. Translation preserves
strictly negative Laurent tails. Put $b=r-j$ for row $j$. The
contribution of the ratio **minus one** in (2) is zero for $b<l$
and otherwise equals
$$
 \delta\binom{b-1}{l-1}t^{b-l}+
             O\big((1+s)t^{b-l-1}\big).                          \tag{3}
$$
Indeed expanding $(X-t-c)^{-l}$ at infinity gives the leading term
from the monic term only. A drop $i>0$ of the second factor costs
$O((1+s)^i)$ while reducing the power of $t$ by $i$.
The estimate is uniform for bounded centered $P$ and bounded
divisors. No distinctness or root condition is needed on their zeros.

Write $w=r-3$. Centered rows through degree two can always be set
to zero for these tests. The first productive gate provides $X^2$,
and adding or subtracting a polynomial of degree at most two
preserves the cost and acts homeomorphically on each relevant
budget image. All the charts used below have those readouts.

Let $s=\lambda t^\alpha$, with $0<\alpha<1$ and $\lambda>0$.
There are three cases.

1. If $\alpha>1-l/w$, the rows $j\ge3$ of
   $s^{-r}U_D(sX)$ converge to those of $P$. This follows since
   $b(1-\alpha)-l<0$ for $b\le w$.
2. If $\alpha<1-l/w$, including the alternative $s=1$,
   normalize instead at scale $t^{1-l/w}$. The limit, modulo
   $\Pi_2$, is
   $$ X^r+\delta\binom{w-1}{l-1}X^3 . $$
   All higher changed rows vanish since $b<w$ there. This is a
   regular target for both signs by [CUBIC-LINE](CUBIC-LINE.md)
   and reflection followed by a dilation. At degree 32 it is
   regular on **all three groups of programs** by
   [J15](../degree32/function-field-abc/J15/README.md).
3. If $\alpha=1-l/w$, the limit at scale $s$, modulo $\Pi_2$, is
   $$
        P+\lambda^{-w}\delta\binom{w-1}{l-1} X^3 .                 \tag{4}
   $$
   In this case one can keep the entire cubic profile of a
   general target, with the other retained coordinates common.

The reference itself has normalized target $P$ exactly. These
statements use strict interior or strict gap conditions on the
limiting profiles. They make no inference about which side of
a limiting boundary is covered.

## 3. Proof of the real separation

For a whole chosen group take $P$ inside the required gap and choose
$$
           1-(k+1)/w <\alpha<1-k/w .
$$
Here $d<w$ and one can insist on $0<\alpha<1$. For $l\le k$ the
quotient is regular for large $t$. For $l>k$ it lies in the same
open gap component as $P$. Indeed the normalized representatives
converge and the normalization uses positive dilation, translation
and quadratic corrections, each connected to the identity.
For a single prescribed target, even one on an exceptional stratum,
use $s=1$ and $D_0$ at that test. Its exact cost is preserved while
the other quotients are regular.

For a cut use $\alpha=1-(k+1)/w$. At a general fixed choice of
the rows $4,\ldots,r-2$ meeting a gap, the open gap on the cubic
line is a finite union of bounded intervals. Boundedness follows
from CUBIC-LINE. Immediately beyond each **outermost** endpoint
the exterior interval can be taken regular. To see this, one
may use the regular locus given by actual full-rank real inverses
over all program templates on smooth parameter strata satisfying
the degree constraints. Equivalently use a finite semialgebraic
real analytic stratification of their semialgebraic graphs and take submersive pieces.
The omitted critical values have smaller dimension by Sard and
semialgebraicity. Hence, on a general line of this parallel family,
the closure of the attainable set away from the regular open
locus contributes at most finitely many points. In this reasoning
the degree is imposed before taking the closure. The fixed rows
can be chosen general since the gap is open. One can also use
the dominant centered charts at 32 and 44, ignoring their lower
dimensional exceptional images.

In (4) choose the cubic of $P$ to put a strict cut between the
two groups of different coefficients $d_{k+1}$ at such an endpoint.
Take $\lambda$ large enough that the resulting finitely many values
all lie in the two adjacent intervals. The two outermost endpoints
allow either order of gap and regular side. All other groups have
$l\le k$ and are regular. This proves the cut on the distinguished
list; regularity here need not be on each individual chart.

Here is how to make the **other degrees** regular at the same time.

* For $n=56,r=44$ every degree-32 quotient, scaled by $t$, has
  limit $\pi_{X^{24}}(X^{12}(X+1)^{44})=\pi_{X^{12}}((X+1)^{44})$.
  This is regular by [AFFINE-GAPS (1)](AFFINE-GAPS.md). Choose a
  fixed $R$ in (1).
* After choosing $t$, replace $P_{s,t}$ by $P_{s,t}+aX$. All
  quotients on the distinguished list merely acquire free affine
  terms. Any quotient of smaller degree is unchanged. The dividend
  is regular for large $|a|$ by AFFINE-GAPS. When $n=56,r=32$
  each intermediate degree-44 quotient changes by $a$ times a
  monic polynomial of degree 13, so is regular for large $|a|$
  by the same binomial certificate. All assertions hold
  simultaneously since the lists are finite.
* When the distinguished target is $N$ itself simply translate
  $N$ far enough, as in AFFINE-GAPS.

This proves §1. No shared prefix or uniform parameter bounds have
been assumed. These conclusions rule out pointwise gap detection
by a prescribed finite menu of tests of the other degrees even
with a choice among them after seeing the input. They leave open
an implication between **existence** of gaps on different inputs.

## 4. Sharpness of the shared A sign over the reals

Take degree-32 quotients. At $n=56$, group the divisors by
agreement through $d_{21}$, as in QUOTIENT-TOWER. At $n=44$
take individual divisors. On each class the numbers of real
ordered A inverses agree modulo four on general inputs.
Conversely **distinct classes admit all four pairings** of the
two possible residues $0,2$, on open sets with every test regular.
In fact order the classes lexicographically by the divisor
coefficients, stopping at drop 21 or at the end if earlier.
For **any** cut, either residue can be prescribed on its initial
segment and the other on its final segment. This includes uniform
residues and makes no claim about arbitrary nonconsecutive patterns.

Use the odd A divisor $\Sigma_A$ of QUOTIENT-TOWER §2 and the
[real transverse branch](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-quadratic-endpoint.md).
Choose a general real smooth point $P$ of this divisor, avoiding all
other components in the square class. Its equation $f$ does not
use rows through 10 and $f_{11}\ne0$ there. The parity of half
the real ordered count flips on crossing $f=0$. We may first put
the centered cubic of $P$ so far out that all three charts supply
regular real programs in a neighborhood, by J15. This does not
alter the sign representative in QUOTIENT-TOWER §2. All sign
statements concern general points of the two sides.

For a signed nonzero variable $v$ tending to zero, take $s=1/v$
and $t=a/v$ in (1), with **fixed** $a\ne0$ for now. Normalize
each quotient by evaluating at $sX-t-c$ and dividing by $s^{32}$.
Denote these normalized centered targets by $U_i(v)$. They all
extend polynomially to $v=0$ with value $P$. If divisors $D_i,D_j$
first differ at drop $l\le21$, the difference
$f(U_j(v))-f(U_i(v))$ has first possible term at $v^l$ with
coefficient
$$
 (d_{i,l}-d_{j,l})\,df_P\left(
      [P(X)(X-a)^{-l}]_+ -
          \mathbf1_{\{l=1\}}\,P'(X)/32\right).                    \tag{5}
$$
For clarity, in the scaled variable the divisor ratio is
$1+v^l(d_{i,l}-d_{j,l})(X-a)^{-l}+O(v^{l+1})$ in the relevant
Laurent rows. Applying it to the first normalized target gives
(5), with the extra first-order centering correction only at
$l=1$. All lower orders cancel. This derivation works even when
the reference divisor differs from the pair earlier.

The coefficient in parentheses after applying $df_P$ is a
polynomial of degree $21-l$ in $a$ with leading coefficient
$\binom{20}{l-1} f_{11}$. Indeed only row 11 gives the highest
power, and the centering term is constant in $a$. For sufficiently
large positive $a$ and small positive $v$ this yields strict
lexicographic order of the class values up to an overall reversal.
Taking sufficiently large **negative** $a$ and small negative $v$
reverses the order for every pair simultaneously, since
$(-1)^{21-l}(-1)^l=-1$. Within a class the values agree exactly.
The leading signs persist for $P$ in a fixed small neighborhood.

Vary the reference $P$ slightly in row 11. Each resulting value
of $f(U_i(v))$ has derivative near $f_{11}\ne0$. Its unique nearby
zero therefore moves to $P$ as $v\to0$. The strict order separates
these zeros for different classes. Choosing the reference on the
desired side or between two successive zeros proves the sign
assertion. The normalized choices remain in the regular neighborhoods.
Undoing the scaling, including negative scaling, transports all
ordered real inverses bijectively. Make the upper tests regular
as in §3 by adding $a'X$, which has no effect on the high signs,
and use a general small perturbation to avoid all exceptional
algebraic sets. This proves that the sign relation is sharp over
the reals and is compatible with all tests having their smaller
typical costs. In particular vanishing of the half-count modulo
two cannot by itself be used as a gap test.

## 5. How an adaptive divisor must move

A compact list can be infinite. Suppose now $s=1$ in (1), and
let a competing bounded monic $D=D(t)$ agree with $D_0$ through
drop $l-1$, with $1\le l\le d$. Write
$D_0/D=1+\delta_l X^{-l}+\delta_{l+1} X^{-l-1}+\cdots$.
If this competitor fails to have a regular real inverse as
$t\to+\infty$ then, along those failures,
$$
       \delta_l = -\frac{w-l}{l}\frac{\delta_{l+1}}{t}
          -\frac{(w-l)(w-l-1)}{l(l+1)}\frac{\delta_{l+2}}{t^2}
                  +O\left(t^{-1-2(l+1)/(w-2)}\right).             \tag{6}
$$
The estimate holds for bounded $P$. It is unaffected by the affine
term added at the end of §3. Thus even a continuum of proposed
alternatives away from a prescribed first coefficient will fail
to find a gap on these examples. Equation (6) is necessary only.

To prove it, a subsequence with $|\delta_l|t\to\infty$ has a
regular cubic limit after rescaling by
$(|\delta_l|t^{w-l})^{1/w}$. Indeed for rows with $b\ge l$ the
bound in (3) is $O(1+|\delta_l|t^{b-l}+t^{b-l-1})$, so all
higher rows disappear. Hence $\delta_l=O(t^{-1})$.
Now every row with $5\le j\le r-2$ is
$O(1+t^{b-l-1})$ and the fourth is freely assignable **on the
regular cubic charts**. Consequently nonregularity forces the
absolute cubic coefficient to be
$O(t^{w(1-(l+1)/(w-2))})$. Otherwise normalize by the $w$-th
root of its absolute value, setting the free fourth and the
lower readouts aside, to obtain a regular cubic limit.
The cubic in (2) is
$$
 \binom{w-1}{l-1}\delta_l t^{w-l}
 +\binom{w-1}{l}\delta_{l+1}t^{w-l-1}
 +\binom{w-1}{l+1}\delta_{l+2}t^{w-l-2}+O(t^{w-l-3}).
$$
Here $c=O(t^{-1})$, so replacing $t+c$ by $t$ in the three terms
is within the written error. The next coefficient of $P(X-c)$
is also $O(t^{-1})$ and its other coefficients are bounded. Division
gives (6) since $2(l+1)/(w-2)<2$ for the lists under consideration.
This use of the fourth row only supplies regular inverses on the
given charts. It does not treat the full gap as invariant under
a quartic shift.

[An independent long-division check](check_real_quotients.py) compares
(3), (5) and the expansion giving (6) on exact examples at all 48
choices of the degree pair and first differing drop. Run with
Python 3.12 and python-flint 0.9.0. [Replay](real-quotients-replay.txt).
The arguments for all targets above are classical.

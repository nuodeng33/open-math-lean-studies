# O8 — central odd switching without a jump-size restriction

Use the bounded one-live setting and notation of
[the rational return analysis](RATIONAL-SWITCH-RETURN.md#1-statement).
The readout has fixed strict sign on a tail, the trajectory
converges to $(0,u_*)$ with a strictly active training input,
and exactly one gate changes infinitely often. The gate has
opposite label to the readout. Other ties may have fixed
statuses. Use the oriented gradient and slope fraction of
that analysis, with nonzero transverse part.

**Theorem.** For every fixed rational slope fraction
$\alpha\in[0,1]$ and all sufficiently small fixed positive
steps, this event is null for an absolutely continuous
initial law. The step bound may depend on the data and
fraction. No bound on the ratio of the jump to the transverse
gradient is required.

Only reduced fractions $p/r$ with $|2p-r|=1$ and odd $r\ge3$
need proof. The [noncentral](RATIONAL-SWITCH-RETURN.md),
[symmetric](SYMMETRIC-SWITCH-RETURN.md) and
[endpoint](ODD-SWITCH-RETURN.md#6-zero-slopes-and-the-probability-consequence)
cases have no ratio restriction. We orient the unit normal
as before so $2p=r+1$.

## 1. Which estimates survive a large jump ratio

Write $h>0$ for the step times the transverse norm, $k>0$
for the step times the jump norm, and $Q$ for the limiting
readout curvature. The [fixed-curvature proof](WEAK-RETURNS-AND-CURVATURE.md#2-bounded-switching-with-an-eventual-readout-sign)
allows us to take $Q+\eta$ sufficiently small. Use the
[second-order normalization](RATIONAL-SWITCH-RETURN.md#2-a-second-order-normalization),
including $x=Z/(kA)$,
$d_0=(Q+\sqrt{Q^2+4h^2})/2$ and $d=d_0+O(d_0^2)$.
Now $K=k/d$ is merely bounded by a data constant, since
$h\le d_0$. This is sufficient for the bounded orbit and
Taylor estimates in [the odd proof, §§1–3](ODD-SWITCH-RETURN.md).
In particular the two rotation words from zero are unchanged.

Use the starts just after a forward or backward departure
from repetitions of $W_+$, the positive length-$r$ word.
They have coordinate $0<z\le d+O(d^2)$, with
$z=d+O(d^2)$ after a backward departure. An eventual
periodic word is null by the tube argument below. Otherwise
there are infinitely many departures. For clarity, in the
initial approach to a reset one may start within
$1/(2r)+O(d)$ of zero by the rotation grid. Negative
starts there advance by at least $d/3$ per negative
block. Positive starts use the positive word until its
first changed sign. With $n$ complete positive blocks the
two possible segments are

* $F$, then $j_*$ further steps to a positive value near
  zero at the upper boundary, of duration $rn+j_*$,
  where $1\le j_*<r$ and $j_*p\equiv-1\bmod r$.
* $B$, then one negative block after a crossing below
  zero, of duration $rn+r$.

For each prescribed type and $n$ the whole word is fixed.
In this statement and below the expansion for a complete
positive block is
\[
 z_{\rm next}=(1+rd)z-r\theta d^2+O(d^2 |z|+d^3),\qquad
 \theta=\frac{r^2-1}{24r}\left(1-\frac{2K^2}{r^2}\right).
                                                               \tag{1}
\]
This is equation (2) of the odd proof. Exiting forward
requires the last positive start to be $1/r+O(d)$,
by the prefix sign test there. Near $1/r$ the change
per block is $d+O(d^2)$ regardless of $\theta$, yielding
the same forward reset bound. On exiting backward the
negative value is $O(d^2)$ by (1), giving the same
backward reset. All other sign tests use fixed nonzero
margins. Thus these segment rules use only boundedness
of $\theta$, not its sign or its separation from one.

## 2. Weight of a return

As in the [pullback proof](RATIONAL-SWITCH-RETURN.md#5-pullback-volume-at-the-actual-fixed-step),
use rational upper bounds $a_*$ on successive amplitude
ratios and lower bounds $b_*$ on absolute extension
determinants, both $1-d+O(d^2)$ with strict slack. A word
of length $m$ costs at most a fixed constant times
\[
                  w^m,\qquad w=a_*^3/b_*=\exp(-2d+O(d^2))
\]
in initial volume on the localized tail. Indeed the readout
and the two hidden coordinates perpendicular to the fixed
limiting line cost a joint $O(a_*^{3m})$ in terminal
volume, by summability of future increments on that tail.
Each mask is injective on the chosen ball and inverse
volume costs at most $b_*^{-m}$ per word. Count **words**
with these multiplicative weights. The localization
constant multiplies the final sum once.

Write $S_F,S_B$ for upper bounds on the sums of weights
of possible segments of each type from either reset. Each
$n$ contributes at most $w^{rn}$, so in particular
\[
                        S_B\le(1+o(1))/(2rd).
\]
Here and in the segment counts little-oh is for small $d$
after sufficiently late tail resets at the given parameters.

If $\theta<-1/4$, (1) excludes a backward departure and
$z_{\rm next}\le(1+rd+Cd^2)z+Cd^2$. From a reset,
reaching $1/r+O(d)$ takes at least
$(\log(1/d)-O(1))/(rd+O(d^2))$ full blocks. Thus $S_F=O(d)$
by summing a geometric series, sufficient for nullity.

For $\theta\ge-1/4$ use instead
\[
       z_{\rm next}\le (1+rd+Cd^2)z+rd^2/4+C d^3.
\]
Adding $d/4+C'd^2$ to $z$ absorbs the additive term.
The initial shifted coordinate is at most
$(5/4)d+O(d^2)$. Thus any forward departure requires
\[
 (1+rd+Cd^2)^n\ge
                   \frac{1-O(d)}{(5/4)rd}.
\]
Consequently
\[
               S_F\le (1+o(1))(5/4)^2\,rd/2 .               \tag{2}
\]
The exponent errors here are $O(d\log(1/d))$.

## 3. Consecutive backward departures

It suffices in the range $-1/4\le\theta\le1+\delta$ to
bound the weight $S_{BB}$ of possible backward segments
starting just after a backward departure by $1/3$, where
$\delta>0$ is a sufficiently small fixed constant.

For $\theta\le1-\delta$, the backward reset $d+O(d^2)$
strictly increases by (1), and keeps increasing until the
upper exit. There is no such consecutive pair. For
$|\theta-1|\le\delta<1/2$ put $t=\theta-1$ and $v=z/d$.
If $z>2d$, the lower bound in (1) again forces strict
increase up to the forward exit. Thus on the segment
under consideration all pre-block values satisfy
$0\le v_i\le2$. We have
\[
 v_0=1+O(d),\qquad v_n=O(d),\qquad
 v_{i+1}-\theta=(1+rd)(v_i-\theta)+O(d^2),
\]
including the final crossing below zero, before the
one negative block. Iterating **backwards** from there
gives
\[
       (\theta+O(d))(1+rd)^{-n}=t+O(d),                      \tag{3}
\]
since the absolute errors sum with a geometric factor at
most $1/(rd)$. All constants are uniform in this window.

Fix $C_0$ larger than twice the error constants in (3).

* For $t<-C_0d$ there are no such $n$.
* If $|t|\le C_0d$, then $(1+rd)^{-n}\le C d$.
  Summing over all $n$ above this lower cutoff gives
  $S_{BB}=O(d)$, since
  $w^r=(1+rd)^{-2+O(d)}$.
* If $C_0d<t\le\delta$, taking logarithms in (3) gives
  \[
            n=\frac{\log(\theta/t)}{\log(1+rd)}+O(1/t).
  \]
  Thus at most $C/t$ integers occur. Each costs at most
  $Ct^2$ by (3), since $d|\log t|$ stays bounded. Therefore
  $S_{BB}\le C t$. The constants were obtained on the
  whole window up to $1/2$. Choose $\delta$ sufficiently
  small and then $d$ small to get the desired bound.

Group successive segments through the next forward departure.
The weight per group is bounded by
\[
       \left(1+\frac{S_B}{1-S_{BB}}\right)S_F
                          \le 75/128+o(1)<1.
\]
Arbitrarily many groups therefore cost zero limiting volume.
An infinite tail of backward departures has zero volume
separately by $S_{BB}\le1/3$ after the first. Localize by
countably many balls, tail starts, rational $a_*,b_*$,
integer lower cutoffs on forward lengths and integer
ranges for backward continuations, allowing empty and
unbounded ranges. The estimates hold for the enclosing
ranges themselves, so no uncountable choice of a
trajectory-dependent word set enters the union.

## 4. The remaining window

If $\theta\ge1+\delta$, the proof of
[the induced return](ODD-SWITCH-RETURN.md#5-the-range-rge25)
applies directly. Indeed (1) puts every positive reset
below the fixed value $\theta d$ by at least $\delta d/2$.
Every return is backward and the counts of positive blocks
between negative blocks are between $c/d$ and $C/d$.
The proof there centers the second coordinate at positive
block starts, obtaining $O(d^4)$ errors per positive block
and $O(d^3)$ error on the negative block. It needs only
bounded $K$ for these Taylor estimates. The normalized
return slope $\theta/(\theta-1)$ belongs to a compact
subset of $(1,\infty)$ since $\theta$ is also bounded above.
The weak-word count and fixed-block transfer there now
give nullity uniformly in this window.

Combining the windows and the earlier curvature argument
proves the theorem. This result does not concern irrational
slopes or multiple gates recurring together.

An independent AI audit checked the window estimates and
the volume count. Run `python -B verify_o8_odd_windows.py`
for finite checks of the segment and weight estimates and
`python -B verify_o8_odd_returns.py` for the underlying
block expansion. These checks are separate from the
asymptotic proof.

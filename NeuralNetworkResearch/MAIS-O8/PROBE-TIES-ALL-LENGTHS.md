# O8 — the probe decision at every length on the eventual-sign event

Use the [original absolute encoding](ZERO-DIVERSITY-FINITE-DECISION.md)
with $L\ge4$, $h=\lceil L/2\rceil$, $X=(1,h,0)$,
$x_{pc}=(1,p,c)$, $v=(0,-1,1)$, $y_{pc}=\operatorname{sgn}(c-p)$,
and $0<\varepsilon\le1$. The data have $0\le p\le L$, $1\le c\le L$,
$p\ne c$. Multiply the weights by $L^2/\varepsilon$, so the resulting
weights $w_{pc}$ are one except on $c=L$, where they are
$W=1+L(1-\varepsilon)/\varepsilon\ge1$. Write
$G_M=\sum_{i\in M}w_i y_i x_i$ for a training mask $M$. The actual
hidden update is $u'=u+\eta a g$ with
$g=\sum_{i\in M}\omega_i y_i x_i/(1+\exp(y_i f_i))$.
When all training logits tend to zero,
$2L^2g/\varepsilon-G_M\to0$ independently of mask changes.

**Theorem 1.** At any finite width and any fixed step, suppose the
training logits tend to zero and a train-live neuron has eventually
strictly positive readout and converges to $(0,u_*)$. If its training
mask changes infinitely often and $u_*\cdot X=0$, this neuron's
probe preactivation is eventually strictly positive.

## 1. The geometry of a possible recurrent tie

Work with a recurrent mask, meaning that the mask changes infinitely
often. The origin is excluded by the
[finite potential argument](ALL-DIVERSITY-ORIGIN-MASKS.md). Nonzero
supporting endpoints (all training preactivations nonpositive) are
excluded by [the face argument](BOUNDED-OFFSETS-AND-DIAGONAL.md),
which uses only the stated convergence and vanishing-logit hypotheses.
Thus there is a strict active set $J\ne\varnothing$ at $u_*$. Taking
the limit of the readout increment gives
\[
 u_*\cdot G_J=0.
\]
In particular $J$ contains both labels. A negative training gate must
change infinitely often, since otherwise only matching-label gates
could change, contradicting the finite potential. Hence there is a
negative tie at the limit.

A nonzero vector perpendicular to $X$ and a training input has the form
\[
 u_*=b(-h,1,\lambda),\qquad b\ne0,\qquad
 p+\lambda c=h\quad\text{on every tie}.
\]
If $b>0$, then $\lambda<1$: for $\lambda\ge1$ each active negative
has an at least equally active positive mirror of at least its weight,
and $(0,L)$ is strictly active as well. This contradicts balance.
A strict positive gate gives $(1+\lambda)L>h+1$, hence
$\lambda>-1/2$. If $b<0$, then $\lambda>1$ by the mirror argument
for $\lambda\le1$, with the extra positive $(0,1)$.

For any $G$ perpendicular to $u_*$ and any tie of coin coordinate $c$,
\[
 x_{pc}\cdot G=A_c X\cdot G+c B_\lambda v\cdot G,
 \quad
 A_c=1+\frac{ch(1-\lambda)}{1+h^2+\lambda},
 \quad
 B_\lambda=\frac{1+h^2+\lambda^2}{1+h^2+\lambda}.            \tag{1}
\]
Both coefficients are positive, since the numerator of $A_c$ is
$1+h(p+c)+\lambda$. This follows by eliminating the position
coordinate using $G_p=hG_0-\lambda G_c$. For every late mask $M$,
$G_M$ is perpendicular to $u_*$ and $v\cdot G_M\ge1$.

In the actual dynamics let $d_k=v\cdot(u_*-u_k)>0$ on the positive
readout tail. It equals $\sum_{l\ge k}\eta a_l v\cdot g_l$, where
$v\cdot g_l$ is bounded below by a positive constant because $J$ is
active. Since $u_*\cdot g_l\to0$, we have
$u_*\cdot(u_*-u_k)=o(d_k)$. Applying (1) to the orthogonal projection
of $u_k-u_*$ onto $u_*^\perp$ therefore gives, for any limiting tie,
\[
 x_{pc}\cdot u_k=A_c X\cdot u_k-c B_\lambda d_k+o(d_k).       \tag{2}
\]
If the probe is nonpositive late enough, **every tied gate is off**.
If $X\cdot G_J<0$, the probe then decreases strictly, remains
nonpositive by (2) and cannot converge to zero. Thus it suffices to
exclude recurrence when $X\cdot G_J\ge0$.

## 2. A negative tie cannot recur when the strict probe slope is nonnegative

First suppose $b<0$. Then $\lambda>1$ and all top gates are strictly
off. Every strict positive with $p\ge1$ has its negative mirror
strictly active. Each such pair contributes $-h(c-p)\le-h$ to
$X\cdot G_J$. Each unpaired negative contributes at most $-1-2h$.
There is at least one strict negative. The remaining positives have
$p=0$, and number at most $h-1$. Thus $X\cdot G_J<0$.

Suppose $b>0$ and $X\cdot G_J\ge0$. Write $\lambda=t/s$ in lowest
terms with $s>0$. All tied negatives have the form
$(p,c)=(h-jt,js)$ for $j\ge1$, $j(s+t)\le h-1$, and there is
at least one. The first, $Y=x_{h-t,s}$, is in range: for $t<0$
its position is no larger than that of any tied negative, and for
$t\ge0$ it is at most $h$. Put
\[
 G_- = G_J-\sum_{\text{tied negatives}}x_{pc}.
\]
For every late mask and every training input $x$,
$G_M\cdot x\ge G_-\cdot x$, by positivity of all input products.
We show $G_-\cdot Y>0$. This suffices for every tied negative:
if $X\cdot G_-\ge0$ use (1) and $v\cdot G_->0$ directly, and if
$X\cdot G_-<0$ divide (1) by $c$ and use that $A_c/c$ decreases.
Then every tied negative preactivation is strictly increasing on a
tail for the actual updates. This contradicts recurrent changes of
at least one negative gate.

By (1) the strict term $G_J\cdot Y$ is at least
$s B_\lambda v\cdot G_J$. There are three cases.

**Positive slope $0<\lambda<1$.** Here $s\ge2$,
$s\le h-1$ and $B_\lambda\ge 19/20$.
All negatives with position $p>h$ are strictly active, giving
\[
 v\cdot G_J\ge\sum_{p=h+1}^{2h-1}p(p-1)/2
 =h(h-1)(7h-5)/6.
\]
Each product of $Y$ with a tied negative is at most $2h^2$ since
their positions are at most $h$ and their coin coordinates at most
$h-1$. Their number is at most $(h-1)/s$. Now
$(19/20)s^2(7h-5)>12h$ for $h\ge2$, which proves the strict bound.

**Negative slope $-1/2<\lambda<0$.** Here $s\ge3$, $s+t\ge2$,
$B_\lambda>1$. We have $h\ge4$: if $h\le3$ the only possible
negative tie has $s=3,t=-1,h=3$, contradicting
$(1+\lambda)L>h+1$. For $p=h+k$, $1\le k\le L-h$, all
$c=1,\ldots,2k-1$ give strictly active negatives. Thus
\[
 v\cdot G_J\ge\sum_{k=1}^{L-h}h(2k-1)=h(L-h)^2\ge h(h-1)^2.
\]
There are at most $(h-1)/2$ tied negatives. Each has product with
$Y$ at most $1+2h^2+3hs$ since $h-t<h+s/2$ and $L\le2h$.
The required strict inequality follows from
$2sh(h-1)-(1+2h^2+3hs)\ge4h^2-15h-1>0$.

**Zero slope.** Here $s=1$ and the tied negatives are
$(h,j)$ for $1\le j<h$. Their products with $Y$ sum to
$(h-1)(1+h^2+h/2)$. The positive-slope lower bound on
$v\cdot G_J$ still applies, and exceeds this sum for $h\ge9$
since $h^2-8h-6>0$. For the remaining lengths $4\le L\le16$,
let $T$ be the sum of $p-h$ over the strict top inputs and $R$ the
sum of $y_{pc}(p-h)$ over the other strict inputs. We have $T>0$,
$W=-R/T$ by balance, and the following are the integers
$T(G_-\cdot Y)$ in order of $L$:
\[
 32,\ 56,\ 323,\ 483,\ 1596,\ 2196,\ 5490,\ 7170,\ 15100,\
 19020,\ 35637,\ 43701,\ 75208 .
\]
They are computed by the finite sums above in
`verify_o8_probe_ties.py`. This completes Theorem 1.

## 3. Consequence for one neuron

Use an absolutely continuous initialization. Let $m=1$,
$0<\eta\le 1/(512(2L+1)^3)$, and let $E$ be the event of
eventually fixed strict readout sign. At every $L\ge4$,
\[
 \lim_k\Pr(E,\ f_k(X)>0)
 =\Pr(\text{finite training death with positive frozen probe})
   +\Pr(\mathcal B),
\]
where $\mathcal B$ consists of bounded, never-dead trajectories with
eventually positive readout, infinitely changing training masks and
$u_*\cdot X\ge0$. At $L=4$ the second term vanishes by the
[length-four classification](ALL-DIVERSITY-ORIGIN-MASKS.md).

Indeed unbounded positive survivors eventually have inactive probes
by [the tilted barrier](TILTED-PROBE-BARRIER-AND-LIVE-SWITCHING.md).
Negative readouts cannot give a positive probe. For a bounded survivor
on $E$, summability of $|a_k|$ and convergence to $(0,u_*)$ follow
from projection onto the signed separator and the uniform lower bound
on the residual of every active input. All training logits vanish.
An eventual fixed nonempty mask then has null basin by
[Theorem 5](ZERO-DIVERSITY-FINITE-DECISION.md).
For a recurrent mask, nonzero limiting probes have the stated verdict,
and Theorem 1 decides the exact tie. Apply dominated convergence.

For steps satisfying [the effective reversal bounds](EFFECTIVE-REVERSAL-BLOCKS.md)
this also bounds the gap between limsup and liminf at **every** length
by the displayed Gaussian tail there. Neither $\Pr(\mathcal B)$ nor
the unrestricted probability limit is evaluated by this argument.

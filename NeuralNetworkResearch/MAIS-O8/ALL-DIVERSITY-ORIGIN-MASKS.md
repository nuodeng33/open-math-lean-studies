# O8 — finite mask changes at zero and a width-one verdict for length four

Use the notation and hypotheses of [the backward-cone argument](ORIGIN-AND-TOP-ROW.md).
The following improves its mask conclusion to every $0<\varepsilon\le1$.
The sharper claims about the readout sign and the full mask there
retain their quantitative hypotheses.

## A finite potential for the remaining switches

For a mask $M$ put $G_M=\sum_{i\in M}\omega_i y_i x_i$.
Suppose the readout has fixed strict sign $s$ on a tail, the training
logits tend to zero, and only gates with label $s$ can change on that
tail. Then the mask stabilizes for any fixed $\eta>0$.

Indeed consider any transition $M\to M'\ne M$ occurring infinitely
often. Write $\Delta=G_{M'}-G_M$. Each entering gate contributes
$\omega_i s\,g_k\cdot x_i>0$ to $g_k\cdot\Delta$, since it crosses
from a nonpositive to a positive preactivation and the update is
$\eta s|a_k|g_k$. Each leaving gate contributes
$-\omega_i s\,g_k\cdot x_i>0$ for the same reason with reversed
inequality. Thus $\Delta\ne0$ and $G_M\cdot\Delta\ge0$ by taking
the limit $2g_k\to G_M$ along that transition. Consequently
$\|G_{M'}\|^2>\|G_M\|^2$. There are finitely many possible
transitions. After discarding all changes occurring finitely often
the potential must increase strictly at each change, proving the claim.

## Eliminating every origin switch

**Theorem 1.** At any finite width, any $L\ge4$, $0<\varepsilon\le1$
and $\eta>0$, suppose training logits tend to zero, the unit remains
train-live with eventual strict readout sign $s$, and $u_k\to0$.
Its training mask is eventually constant.

As before write $u=(b,r,z)$, $d=-s\,v\cdot u>0$, $v=(0,-1,1)$,
$|b|\le d$. Strict signs of limiting gradients that hold for each
of finitely many admissible masks hold for actual gradients on a
common late tail.

For $s=-1$, $z-r=d$. Every active negative $(p,c)$ has its positive
mirror $(c,p)$ active, with preactivation larger by $(p-c)d$.
The mirror has at least the same weight. Their joint contribution
to $G_M$ is $\varepsilon(p-c)v/L^2$ plus a nonnegative multiple of
the mirror input. Thus $G_M$ has strictly positive inner product
with every positive input, even if only unpaired positives are active.
All positive preactivations eventually decrease strictly to zero,
so they remain on. The finite potential applies.

For $s=+1$, $r-z=d$ and $r>0$ by liveness. Put $X=x_{L-1,L}$.
When $X$ is off, all top inputs are off. The partner argument of
[the preceding note](ORIGIN-AND-TOP-ROW.md) gives $g_k\cdot X<0$
at every such late step independently of $\varepsilon$. Thus the
off state would persist with a strictly decreasing gate tending to
zero, an impossibility. Hence $X$ is eventually active and so is
$x_{L,L-1}$, whose preactivation is larger by $d$.

For a vector $w=(w_0,w_p,w_c)$ define
$\Phi(w)=2w_0-v\cdot w-w_p/(L-1)$. A top positive of gap $j=L-p$
has $\Phi(x)=(1-j)(L-2)/(L-1)\le0$. A matched off-top pair with
$j=c-p>0$ has $\Phi(x_{pc}-x_{c+1,p+1})=-2j+(j+1)/(L-1)<0$.
Each unpaired active negative also has $\Phi(-x)<0$.
The partner bijection uses only $r>0$ and $r-z=d$, so it still
applies to the off-top points when $X$ is on. At least one negative
is active. Hence $\Phi(g_k)<0$ on a tail. Summing backwards gives
$\Phi(u)=2b+d-r/(L-1)>0$, so $b>-d/2$.

At each $c=1,\ldots,L-1$ the smallest negative gate is at $p=c+1$,
of value $b+r+c(2r-d)$. For $2r\le d$ the minimum over $c$ is
$u\cdot X+d>0$. For $2r>d$ it is $b+3r-d>0$. Thus all negative
gates stay on. Only gates of label $s$ can change and the finite
potential finishes the proof.

## Nonzero limits at length four

Consider a bounded network with all readout signs eventually strict
and fixed. As shown in the preceding note, the network converges,
training logits vanish and every surviving limit satisfies
$\sum_i\omega_i y_i [u\cdot x_i]_+=0$. We use the finite
[nonzero-ray classification](BOUNDED-OFFSETS-AND-DIAGONAL.md) at
$L=4$. The following checks remove exceptional diversity values.

* For a single recurrent tie $(p,c)$ the enumeration gives 15
  interval pieces and no degenerate sectors. For each of the 11
  positive-readout pieces the limiting probe gate is strictly negative.
  In the unnormalized affine representative $u=(-pr-cz,r,z)$
  it equals $(2-p)r-cz$. Both endpoints of every piece give strictly
  negative values, so the same holds throughout.
* For a multiple tie at a nonzero balanced ray, take all strict
  active inputs and all tied negatives, with no tied positives.
  This minimizes $G_M\cdot x_i$ for every tied input simultaneously
  since every training inner product is positive. At every exceptional
  value below $28/55$ the minima over all corresponding rays and ties,
  multiplied by $16\,\mathrm{den}(\varepsilon)$ in lowest terms, are
  positive. In increasing parameter order they are
  $1256,320,436,1096,1176,128,2104,2424,445$.
  At and above $28/55$ the exceptional rays with nonnegative probe
  occur only at $6/11,12/17,24/29$, with minima $376,420,756$.
  Thus for those rays every tied gate is eventually strictly monotone
  for either readout sign. The persistent multiple-tie ray
  $(16,-1,-4)$ and the supporting faces have already been proved
  to stabilize in the cited classification.

These finite assertions are reproducible with
`python -B verify_o8_limit_masks.py` and
`python -B verify_o8_bounded_offsets.py`. Both passed. In particular
the 22 affine endpoints and twelve scaled minima were checked with
rational arithmetic. The finite signs for the origin proof were
also replayed for $4\le L\le64$.

It follows that for every $0<\varepsilon<28/55$, almost every
bounded eventual-sign network at length four either freezes in
finite time or has a negative survivor switching at the ray
$(33,-3,-11)$. Indeed every other recurrent possibility is excluded,
and the basin of a convergent trajectory with a fixed nonempty mask
is null by [Theorem 5](ZERO-DIVERSITY-FINITE-DECISION.md).
For all $0<\varepsilon\le1$, every positive-readout survivor with
recurrent mask has strictly negative limiting probe gate.

**Theorem 2.** For $L=4$, $m=1$, $0<\varepsilon\le1$,
$0<\eta\le 1/(512(2L+1)^3)$ and Gaussian initialization of any
positive scale, let $E$ be the event that the readout eventually
has a fixed strict sign. Then
\[
 \lim_{k\to\infty}\Pr(E,\ f_k(x_*)>0)
 =\Pr(\text{finite training death with positive frozen probe}).
\]
Indeed a bounded positive survivor almost surely has a recurrent mask
and therefore a strictly negative limiting probe gate. An unbounded
positive survivor has eventually inactive probe by the
[tilted comparison](TILTED-PROBE-BARRIER-AND-LIVE-SWITCHING.md).
Negative readouts cannot yield a positive probe. Finite-time zeros
of the readout are null, and train-dead units freeze. Apply dominated
convergence to the indicator restricted to $E$.

The theorem leaves $\Pr(E^c,f_k(x_*)>0)$ undetermined. It supplies
neither an unconditional selection law nor an effective error bound
for truncating the infinite union of finite-death events.

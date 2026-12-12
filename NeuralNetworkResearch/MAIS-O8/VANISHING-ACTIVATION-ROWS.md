# O8 — vanishing activation rows in a bounded live network

Fix $m$, $L\ge4$, $0<\varepsilon\le1$ and $R>0$. Use the original
simultaneous update. After the last training death, discard the
frozen units when considering training. Suppose on a tail every
remaining unit satisfies
\[
            [u_j\cdot x_i]_+\le R
                        \quad\text{on every training input}.       \tag{1}
\]
There is **no** bound assumed on readouts or on negative
preactivations.
Use sufficiently small fixed steps depending only on these data.

**Theorem.** The live parameters converge geometrically to finite
limits, with all live readouts tending to zero. If a surviving
unit has no strictly positive limiting training activation, its
readout eventually has a fixed strict sign and its training mask
eventually stabilizes. In fact, on a sufficiently late tail
\[
 |a_{j,k}|\ge c\,\|(a_{j,k},u_{j,k}-u_{j,*})\|
\]
for such a unit, with $c>0$ uniform in the indicated data.
No sign, overlap, relative decay or fixed-mask hypothesis on
the other units is needed.

Consequently under absolutely continuous initialization the event
that at least one unit survives and **every** surviving activation
row tends to zero under (1) is null. In particular one may take
$R=1$ for the event that the activation rows all vanish. This
choice needs no a priori bound on any parameters.

## 1. Convergence under an activation cap alone

We first bound the readouts. Take $B=2L+1$. Fix one survivor, write $A=|a|$ and
$P=\sum_{\rm active}\beta_i$, with $\beta_i$ the actual residuals.
On a segment of constant pre-step sign with $A\le M$ let
$D=\sum\eta A P$. The displacement satisfies
\[
                      D\le K(R+\eta M)                       \tag{1a}
\]
with $K$ depending only on $L$. This is the displacement bound
[(3) in the forcing proof](FORCED-REVERSAL-BUDGET.md#2-large-readouts-on-a-segment-with-small-total-q)
on the whole grid with $w=b=R/M$ when $M>0$. For clarity,
the norm of the displacement on a prefix lies between $D/\sqrt2$
and $BD$ for the prefix clock, by the signed separator. In the
squared displacement telescope a wrong-label gate contributes
a linear factor bounded by its initial rectified height $R$.
A matching-label gate contributes at most $R+B^2D_0$, where
$D_0$ is the clock strictly before the latest first activation
of an initially inactive matching gate, or zero if none. This
bounds its possible initial negative depth. The quadratic
correction is at most $\eta B^2 M D$. Hence
$D^2/2\le 2(R+B^2D_0)D+\eta B^2 M D$. Apply the same bound
recursively to that shorter prefix. Each iteration removes
at least one first activation and there are at most $L^2$.

At each step $|\Delta a|\le\eta R P$. Fix $\eta\le1$ and
$H=(4K+4)R$, increasing $K$ to at least one. On any segment
with pre-step $A\in[H,M]$ the total variation of the readout
is at most
\[
         RD/H\le K R(R+\eta M)/H\le M/2 .                    \tag{1b}
\]
The sign cannot change on such a segment since each increment
is at most $R$. On any finite prefix of a run above $H$ take
$M$ to be the maximum pre-step magnitude. Then $M$ cannot
exceed twice the entering magnitude. This bounds all readouts
on the tail, initially allowing dependence on their starting
values. The network logits are consequently bounded, so the
actual residuals are uniformly positive on this trajectory.
Every surviving unit has a nonempty mask at each step. An
infinite run above $H$ would now have $D\to\infty$ with
$M$ bounded, contradicting (1a). After any initial run,
each entrance has magnitude at most $H+R$. Thus eventually
every readout is at most $2(H+R)$ in absolute value.

Enlarge $R$ in the rest of this section to cover this new
readout bound as well. This enlargement depends only on $L$
and the original cap. Use the [joint block estimate](MULTI-LIVE-BOUNDED-CONVERGENCE.md)
with the following change to its constants. The enlarged set with the readout bounds is convex,
being an intersection of slabs and half-spaces. The residuals
satisfy $\beta_i\ge\omega_{\min}/(1+\exp(m R^2))>0$ there.
The logits are uniformly Lipschitz on that set. Indeed changing
one unit contributes at most
$R|\Delta a_j|+R B\|\Delta u_j\|$ to the absolute logit change,
using the norm bound $B$. The readout gradient
$b_j=\sum\beta_i y_i[u_j\cdot x_i]_+$ is uniformly Lipschitz as
well, by the bounded **rectified** gates and the sigmoid derivative.
The frozen-mask hidden components $a_j\sum_{i\in S_j}\beta_i y_i x_i$
are uniformly Lipschitz for all choices of $S_j$. Thus the
projection, gain comparison and integrated error estimates
of §§2–3 there hold with these modified constants. Their
polyhedral estimate uses fixed normal vectors and is independent
of the displacement of the path from the origin.

The only endpoint use of bounded hidden vectors in the loss
argument is $\lim f_i=0$ once $a_j\to0$, which follows from (1).
We obtain finite limits by summability of the increments. With
$r_k$ the joint distance to that limit, for a fixed block length
$T$ and suitable constants on the tail,
\[
                 r_{k+l}\le C_k \exp(-c_0\eta l)
                      \qquad(l\ge0),                           \tag{2}
\]
where $C_k\to0$ for the fixed step and path. This follows by
summing the geometric block bounds on increments. We will only
need the rate $c_0>0$ uniform for sufficiently small steps.
If a nonempty survivor were stationary, its readout would be
zero by strict separation. Below we use that a unit with all
limiting gates nonpositive and zero displacement would already
be train-dead.

## 2. A single row in the presence of other moving rows

Fix such a unit and suppress $j$. Write $v=u-u_*$,
$z=(a,v)$, $s=\|z\|$ and let $J$ be its limiting tie set.
After discarding the strict negative gates, define
\[
 H(v)=\tfrac12\sum_{i\in J}\omega_i y_i [v\cdot x_i]_+,\quad
 F(z)=a H(v),\quad M(z)^2=a^2+H(v)^2 .
\]
For a mask $A$ of active ties let
$h_A=\frac12\sum_{i\in A}\omega_i y_i x_i$ and
$D_A(z)=(H(v),a h_A)$. In its actual mask this is the branch
gradient of $F$. Our update is
\[
  z_{k+1}=z_k+\eta(D_{A_k}(z_k)+e_k),\qquad
                  \|e_k\|\le C r_k s_k .                      \tag{3}
\]
Indeed the error in every half-residual is $O(r_k)$ by (1)
and the limiting readouts. The error in the readout step is
multiplied by a gate bounded by $B\|v\|$, and the hidden error
by $|a|$. This **relative** factor is essential when one unit
is much smaller than the others.

Take $T$ large enough for the single-unit finite polyhedral
estimate of the [block proof, §1](MULTI-LIVE-BOUNDED-CONVERGENCE.md#1-a-finite-estimate-for-a-polyhedral-function-along-a-discrete-path),
using the finitely many possible tie sets, and decrease the
upper bound on $\eta$ accordingly. In (2) exponential decay in
ordinary steps does not require the two block lengths to agree.
For a block starting at $k$ put $\delta_k=\max_{0\le i<T}r_{k+i}$
and $h=\eta T$. Then
\[
 \begin{split}
 F(z_{k+T})-F(z_k)&\ge c_1 h M_k^2-C h\delta_k^2 s_k^2,\\
 \max_{0\le i\le T}\|z_{k+i}-z_k\|&\le C h(M_k+\delta_k s_k).
 \end{split}                                                   \tag{4}
\]

Here are details for (4). Both $M$ and all $D_A$ are uniformly
Lipschitz, and $\|D_A\|\le B M$. Iterating (3) over the fixed
block gives the second bound by a geometric sum, for
$\delta_k\le1$ and small $h$. When $M_k\ge K\delta_k s_k$
and $M_k>0$, the velocities divided by $M_k$ are uniformly
within $C(h+1/K)$ of $D_{A_{k+i}}(z_k)/M_k$. Freeze at $z_k$
using the piecewise linear function
\[
       (b,w)\longmapsto (H(v_k)b+a_k H(w))/M_k .
\]
All pre-step masks are nonempty. Projection on the unit direction
of $(H(v_k),a_k(0,-1,1))$ gives a positive lower bound independent
of the path, since $(0,-1,1)\cdot h_A\ge\omega_{\min}/2$.
The normalized increments here are on the path $z/(\eta M_k)$,
whose linear tie tests are unchanged by scaling. Choose $K$
large and then $h$ small. The finite drift lemma applies with
a fixed positive projection and a fixed norm bound. Its gain
is at least a positive constant times $T$ by the choice of $T$.
On each segment the true branch gradient differs from the
unscaled frozen gradient by $O(h M_k)$ by the second bound.
Integration along the steps therefore gives true gain at least
$c_1 h M_k^2$. If $M_k<K\delta_k s_k$ instead, all actual branch
gradients on the segments are $O_K(\delta_k s_k)$ and total
displacement length is $O_K(h\delta_k s_k)$ by the same iteration.
The loss in $F$ is bounded by $C_K h\delta_k^2 s_k^2$,
which proves (4) after increasing $C$. If both terms vanish
the state does not move during this block.

## 3. A lower bound at the individual scale

Equation (4) is not a strict Lyapunov inequality for $F$ at every
block. We keep the entire future error in the comparison. Starting
at any sufficiently late $n$, put
\[
 S_n=\sup_{k\ge n}s_k,\qquad
 E_l=-F(z_{n+lT}),\qquad M_l^*=M(z_{n+lT}).
\]
By (2) take $r_{n+lT+i}\le b_n \exp(-c_0 h l)$ for
$0\le i<T$, where $b_n\to0$ at fixed step. Hence
\[
 E_{l+1}\le E_l-c_1 h(M_l^*)^2+C h b_n^2 S_n^2 e^{-2c_0hl}.
\]
As $E_l\to0$, summing from any $l$ to infinity shows
$E_l\ge-C' b_n^2 S_n^2 e^{-2c_0hl}$ uniformly in small steps.
Put $D_l=b_n^2 S_n^2 e^{-2c_0hl}$ and $U_l=E_l+A D_l$.
Choose $A$ so large that $U_l\ge D_l$ and
$A(1-e^{-2c_0h})\ge(C+1)h$ for all allowed $h$. Then
\[
 U_l-U_{l+1}\ge c_1 h (M_l^*)^2+hD_l,\qquad
 U_l\le (M_l^*)^2/2+A D_l .
\]
The second inequality uses $|a H|\le M^2/2$. It follows that
$U_{l+1}\le(1-c_2 h)U_l$ for fixed $c_2>0$.

To control the **length** of the tail uniformly in small steps,
group the block indices into successive batches of
$J_0=\lceil 1/h\rceil$. By Cauchy–Schwarz and the last two
bounds, on the batch beginning at $l$,
\[
 \sum_{j=l}^{l+J_0-1} h(M_j^*+\sqrt{D_j})
      \le C\sqrt{U_l}.
\]
The square roots at successive batch starts decrease at least
geometrically with ratio $e^{-c_2/2}$. By (4), the displacement
from every state on the tail to its limit is at most the sum
of these block bounds up to a fixed factor. This also controls
the unfinished block at the starting state by twice its maximum
displacement. Thus $S_n^2\le C''U_0$ with constant independent
of $n$ and small step. Absorb $C''A b_n^2 S_n^2$ for late $n$.
We conclude
\[
                  -a_n H(v_n)\ge c S_n^2\ge c s_n^2.          \tag{5}
\]
Since $|H(v_n)|\le B s_n$, the asserted magnitude bound follows.
Also $|\Delta a_n|\le B\eta s_n$ by the actual residual sum.
With sufficiently small step the sign is fixed. This argument
does not divide by the total network distance to conclude a
bound proportional to the individual distance.

## 4. Masks and nullity

For $u_*=0$ the [origin mask argument](ALL-DIVERSITY-ORIGIN-MASKS.md)
now applies. For $u_*\ne0$ the ties form an exposed supporting
face and the [face argument, §5.1](BOUNDED-OFFSETS-AND-DIAGONAL.md#51-all-nonzero-supporting-boundary-endpoints-have-eventually-constant-masks)
applies. The latter uses only the chosen unit's sign and
convergence, the actual update and the limiting half-residuals.
Its comparison on the bottom edge uses the equal positive
weights at $c=1$. Neither argument requires fixed masks of the
other units.

If every surviving unit has such a limit, all masks eventually
stabilize. The [fixed-mask nullity argument](ZERO-DIVERSITY-FINITE-DECISION.md)
applies. Alternatively the [hidden slice estimate](HIDDEN-SLICE-VOLUME.md)
gives a direct volume proof. Fix the nonempty final masks. Each
half-gradient $w_j$ is nonzero by the strict separator, and
the limiting Gram matrix here is zero. Each hidden limit lies
in $w_j^\perp$, since all active limiting gates are zero.
There is one mask word after reset. With $s$ survivors the
terminal hidden coordinates lie in a tube about a codimension
$s$ subspace of thickness $O(\exp(-c_0\eta n))$ by (2).
Pullback volume on each fixed initial-readout slice is at most
\[
          O\left(\exp(-s c_0\eta n)(1-D\eta^2)^{-3sn/2}\right)
\]
inside the local balls of that estimate. The exponent is
negative for sufficiently small fixed step. Restrict to bounded
balls, integer tube constants, a countable cover of the
permitted endpoint neighborhoods and finite reset times. Fubini
and the finite-time absolute-continuity argument give the stated
nullity. Large negative preactivations do not enter the
linearization at a fixed endpoint, and the required local ball
may depend on that endpoint.

In fact the same nullity proof works whenever all masks
eventually stabilize under (1), allowing nonzero limiting
activations. The Gram norm is bounded by (1), and the endpoint
hyperplanes still follow from balance and convergence of the
readouts. Hence off a null set a nonempty bounded live
subnetwork as in (1) has a unit with both a positive limiting
training gate and a recurring mask change. This does not settle
the case of multiple nonzero rows with small or zero overlap,
or a zero row interacting with such a changing row.

Independent AI review checked the readout bound, projected
gain, block summation and volume localization. Run
`python -B verify_o8_vanishing_rows.py` for the finite
displacement constants, 335 relative error checks with controlled
rational residual differences and 540 modified energy comparisons.
These checks do not simulate an infinite logistic orbit or
establish a null set by sampling.

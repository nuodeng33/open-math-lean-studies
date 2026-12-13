# O8 — one recurrent gate at any length

Let $L\ge4$, $0<\varepsilon\le1$ and take any absolutely
continuous initialization at width one. For all sufficiently
small **fixed** positive steps depending only on the data,
the event of infinitely many readout reversals and at most
one recurrent training gate is null. Here a gate is recurrent
if its status changes infinitely often. This count can be
strictly smaller than the number of zero limiting gates.
The statement holds also after a finite reset to one live row
by [finite-time absolute continuity](ZERO-DIVERSITY-FINITE-DECISION.md).

Use [convergence](REVERSAL-ENDPOINTS.md) and
[strict alternation](ALTERNATION-AND-NULL-FAST-LIMITS.md).
We can work off finite ties and readout zeros and the cited
null sets. The limit is $(0,u_*)$ with at least one strictly
positive training gate and $q=Q_\infty-1\in(0,1)$. Write
$\kappa=1-q$. No recurrent gate means a fixed nonempty
mask on the tail, covered by the
[fixed-mask exclusion](ZERO-DIVERSITY-FINITE-DECISION.md#52-any-finite-limit-with-an-eventual-nonempty-fixed-mask-has-a-null-basin).

## 1. One changing status

Orient the labels and readout together to make the
recurrent input $X$ positive. This conjugacy keeps all
margins and hidden updates unchanged. On a late tail the
two possible gradients at zero logits are
\[
 k_0=\tfrac12\sum_{j\in M_0}\omega_j y_j x_j,\qquad
 k_1=k_0+\tau X,\qquad\tau=\omega_X/2 .
\]
Here $y_j$ are the oriented labels. Other tied inputs fixed
on are included in $M_0$. Put $c_i=X\cdot k_i$, so $c_1>c_0$.

* A zero slope is covered by the [zero-slope proof](GENERAL-ZERO-SLOPE.md).
* For $c_0<0<c_1$, apply the [opposite-projection argument](OPPOSITE-PROJECTIONS.md)
  and the [equal neutral case](NEUTRAL-RADIAL-BOUND.md).
  These cover every curvature without a sign test on the
  mutual product.
* For $c_0 c_1>0$ and independent gradients, use
  [the same-sign theorem](SINGLE-TIE-AND-PERSISTENT-RAY.md#2-one-recurring-gate-with-slopes-of-the-same-sign)
  and its neutral continuation. The tail is fixed or
  two-periodic in mask. In the latter case the independent
  gradients give an eigenvalue larger than one by the
  [two-step derivative test](PERIOD-TWO-EXCLUSION.md#4-null-basin-for-two-alternating-masks).

It remains to treat dependent gradients. There is no need
for a grid search over sectors to exclude collinearity.

## 2. The parallel case

Set $e=X/\|X\|$. Both $k_i$ are multiples $\alpha_i e$.
The oriented separator (the original separator times the
original label of $X$) has strictly positive inner product
with $X$ and both gradients. Therefore
$0<\alpha_0<\alpha_1$.

Let $z=e\cdot u$, $b$ be the oriented readout and $i$ the
current status. The actual recurrence is
\[
 b'=-q_j b+\eta\alpha_i z,\quad q_j\to q,\qquad
 z'=z+\eta\alpha_i b-\eta b^2 D_j,\quad D_j>0
\]
with $D_j$ bounded on the tail. The strict sign follows
from positive input products, the sigmoid derivative
and a nonempty strictly active set. In pairs with
$b=P>0,b'=-N<0$, the middle gate exceeds the starting
gate. A positive starting gate gives $N\le(1-\kappa/2)P$
eventually. Thus the next starting gate exceeds this
positive value by at least
$\eta\alpha_1\kappa P/2-O(P^2)>0$, an impossible
perpetual increase toward zero. All late starts are off.

A negative middle gate gives $P_+\le(1-\kappa/2)N$
eventually, where $P_+$ is the next positive amplitude.
The following start stays off, so the next middle gate
is even more negative by the two off updates, again
impossible. All late middles are on.

Set $\gamma=\alpha_0/\alpha_1$. If $q>\gamma$, then
$N/P\ge q_j$ at the negative starts, so the gate drops
strictly between starts, a contradiction. For $q\le\gamma$
consider the product of the two mask derivatives on
the plane of the readout and $e$. Writing $x=\eta\alpha_0$,
$y=\eta\alpha_1$, the determinant at one is
\[
 \begin{split}
 \det\left(
 \begin{pmatrix}-q&y\\y&1\end{pmatrix}
 \begin{pmatrix}-q&x\\x&1\end{pmatrix}-I\right)
 &=q(x^2+y^2)-2xy+x^2 y^2\\
 &\le y^2[-\gamma(1-\gamma^2)+\gamma^2y^2]<0 .
 \end{split}
\]
The step can be chosen small before knowing $q$.
The quadratic characteristic polynomial therefore has
a root above one, including at $q=\gamma$. On the other
two directions the product is the identity. Apply the
same local expanding-cone and Fubini argument as for
independent gradients to the two smooth extensions.
This proves nullity also for dependent gradients.
All bounds requiring a minimum over choices use only
finitely many masks, a fixed length and a fixed diversity.

Run `python -B verify_o8_one_recurrent_gate.py` for
the determinant, sign and threshold identities, plus the
case-specific replays in the linked notes. The recurrence
and measure arguments are analytic.

# O8 — escape under a tail bound on squared residuals

Use positive diversity, any fixed finite width $m$, length
$L\ge4$, and any fixed $\eta>0$ with the simultaneous logistic
update. Let
\[
 x_k=\|\Theta_k\|^2,\qquad
 \mu_k=\min_i F_i(\Theta_k),\qquad
 \tau_k=\eta\sum_i\frac{\omega_i}{1+\exp F_i(\Theta_k)},\qquad
 B=2L+1,\quad C=64B^2+1 .
\]
Here $F_i$ are the signed training logits. Write
$V_n=\sum_{k<n}\tau_k^2$.

**Theorem.** Suppose the training loss tends to zero, or
equivalently $\mu_k\to\infty$. If
\[
              \liminf_{n\to\infty}\frac{V_n}{\log x_n}
                                    <\frac{1}{CB^2},          \tag{1}
\]
then [escape](FOUR-LOG-ENTRY.md) occurs. Conversely escape
implies finite $V_\infty$ by [the margin rates](POSITIVE-MARGIN-LEVELS.md).
In particular it suffices that on a tail $x_k\to\infty$ and
\[
       \mu_k\ge\log x_k-\log\log x_k+C_0                       \tag{2}
\]
where $C_0$ can be any constant with $\eta e^{-C_0}<4/(CB^2)$.
This is a **tail hypothesis**. The preceding four-log test
only needs one vertex and has a larger coefficient in the
norm. There is no hypothesis that the rows have fixed signs.

## 1. Rows that never lock

Write $\lambda_{i,k}=\eta\beta_{i,k}/\tau_k$ for the
probabilities on inputs. At one row the exact update is
\[
     a'=a+\tau u\cdot h,\qquad u'=u+\tau a h,\qquad
 h=\sum_{i:u\cdot x_i>0} y_i\lambda_i x_i .
\]
Since $\tau\to0$, after a finite reset we can take
$\tau\le1/(8B^3)$ on every step. Put $v=(0,-1,1)$.
We have $v\cdot h\ge\sum_{\rm active}\lambda_i$
and $\|h\|\le (B-1) v\cdot h$.

Let $I=\|u\|^2-a^2$. The exact identity and its consequence are
\[
 I'-I=\tau^2(a^2\|h\|^2-(u\cdot h)^2),\qquad
                     I'\ge(1-\tau^2\|h\|^2)I .
\]
Thus $I$ is bounded below by the minimum of zero and its
reset value. For $a\ne0$ put $s=\operatorname{sgn}a$ and
$t=s v\cdot u$. Declare a row locked on entry into
\[
       t>0,\qquad\|u\|\le 2Bt,\qquad
                   -4B^2 t^2\le I\le t^2/8 .                 \tag{3}
\]
Take the reset late enough that $\tau\le 1/(8(2B)^3)$.
Then (3) is invariant with fixed sign by the
[one-step cone inequalities](BOUNDED-OFFSETS-AND-DIAGONAL.md#1-improved-sign-lock-step-size)
using $2B$ for the size constant, $\tau$ for the step and
$\lambda_i$ for the weights. These inequalities require
only the pre-step estimates, even for changing step sizes.
In particular $t/2\le |a|\le 3Bt$ and
$t'=t+\tau |a| v\cdot h$.

Consider a row that never locks. Put $H_n$ equal to the
maximum of one, its reset squared joint norm and all its
imbalances through time $n$ after reset. At the beginning
of a run of constant nonzero sign the hidden norm is at
most $2\sqrt{H_n}$. At reset this follows by definition.
At a preceding zero there is no hidden change. At a sign
reversal the preceding magnitude is at most
$\tau B\|u\|$ by the readout update. Thus the preceding
squared hidden norm is at most $H_n/(1-\tau^2 B^2)$
and the hidden step has size at most $\tau^2 B^2\|u\|$,
as required.

During the run $\|\Delta u\|\le B\Delta t$. Thus if at
time $n$ we had $\|u\|>8B\sqrt{H_n}$, then
\[
 t\ge-2\sqrt{2H_n}+(\|u\|-2\sqrt{H_n})/B>\|u\|/(2B).
\]
Together with $|I|\le H_n$ this would give (3). At a zero
readout $\|u\|^2\le H_n$ directly. In particular
\[
 a_n^2\le C H_n,\qquad
 H_{n+1}\le(1+CB^2\tau_n^2)H_n .
\]
Consequently the **whole squared norm** $x_{\rm rest}$
of all never-locked rows satisfies
\[
                          x_{\rm rest}\le C' e^{CB^2 V_n}.
                                                               \tag{4}
\]
The constant may depend on the reset. This includes rows
that eventually die. It uses no exclusion of zero readouts.

## 2. The other rows cannot account for the growth alone

Under (1), along some unbounded sequence of horizons $n$
we have $x_{{\rm rest},k}=O(x_n^p)$ uniformly for all
$k\le n$ after reset, for some fixed $0<p<1$. Indeed
$V_k\le V_n$ in (4).
Suppose escape fails. Eventually $x$ increases to infinity
since $\mu\to\infty$ and
\[
                x'-x=4\tau\sum_i\lambda_i F_i+
                               \|\Theta'-\Theta\|^2 .
\]
By the [one-state criterion](FOUR-LOG-ENTRY.md) we have
$\mu<2\log x$ on the late tail. Call the rows that ever
lock $U$ and reset once more after all their entries.
Let $\tau_U$ be the part of $\tau$ on data active in at
least one such row. The cone estimate in §1 and
$\log(t'/t)\ge\tau(v\cdot h)/4$ give
\[
                       \sum_{k<n}^{\rm tail}\tau_{U,k}
                                          =O(1+\log x_n),
\]
since $t\le\sqrt{2x}$ and there are finitely many rows.

Write $x_U$ for their squared norm, $F_{i,U}$ for their
signed outputs. Summing their radial identities gives
\[
 x_{U,n}\le C''+
  8\sum_{k<n}^{\rm tail}\tau_k\sum_i\lambda_{i,k} F_{i,U,k}.  \tag{5}
\]
Indeed the squared movement term in each row is at most
one quarter of the change in $t^2$ by the same
[cone estimate](BOUNDED-OFFSETS-AND-DIAGONAL.md#1-improved-sign-lock-step-size).
The terminal $\sum t^2\le2x_{U,n}$ is absorbed.

On the covered inputs $F_{i,U}\le F_i+B x_{\rm rest}$,
and it is zero elsewhere. For inputs with $F_i\le4\log x$
this gives total cost per step at most
$\tau_U(4\log x+B x_{\rm rest})$. For the others, use
$\tau\ge\eta\omega_* x^{-2}/2$ from the minimum and
$\tau\lambda_i\le\eta\omega_i e^{-F_i}$ to bound the
cost by
\[
             B\tau_U x_{\rm rest}+C'\tau x^{-2}\log x .
\]
The final term is summable: $x'-x\ge4\tau$ eventually
and $x'\le2x$ on this tail by $\tau\to0$, so compare
with the integral of $x^{-2}\log x$. Constants may change
between estimates. Thus on these horizons (5) implies
\[
      x_{U,n}=O\left(1+(\log x_n+x_n^p)(1+\log x_n)\right)
                        =o(x_n).
\]
Together with (4) this is impossible. This proves (1)'s
sufficiency. Under escape the known $O(1/(k\log k))$
residual rate gives $V_\infty<\infty$.

## 3. Checking a tail pointwise

Under (2) we have $\tau\le\eta e^{-C_0}(\log x)/x$ and
$\mu\ge(1-o(1))\log x$. Hence
\[
 \tau^2\le
      \left(\eta e^{-C_0}/4+o(1)\right)(x'-x)/x .
\]
Since $x'/x\to1$, the sum on the right up to $n$ is
at most $(\eta e^{-C_0}/4+o(1))\log x_n$. Thus (1)
holds under the stated constant choice.

Equivalently, among loss-to-zero trajectories without escape,
$V_n/\log x_n$ has lower limit at least $1/(CB^2)$
and (2) must fail infinitely often for the indicated $C_0$.
This does not rule out such trajectories or determine
selection on trajectories where loss does not vanish.

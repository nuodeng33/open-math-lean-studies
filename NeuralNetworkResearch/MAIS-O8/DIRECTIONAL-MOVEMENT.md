# O8 — a movement test allowing unbounded readouts

Use the simultaneous iteration and per-step notation of
[the lagged loss proof](LAGGED-DEEP-GAIN.md) with $L\ge4$,
$0<\varepsilon\le1$ and any fixed finite width. In particular
$\Delta a=\eta g$, $\Delta u_j=\eta a_j h_j$ and $z_{ji}=[U_{ji}]_+$.
Set
\[
 q_k=\|g_k\|^2,\qquad e_k=\sum_j\|a_{j,k} h_{j,k}\|^2,
 \qquad Q_n=\sum_{k<n}q_k,\qquad E_n=\sum_{k<n}e_k .
\]
Here $e_k$ is the actual squared hidden velocity, without
selecting deep gates. Define the signed switch cost
\[
 S_k=-\frac1\eta\sum_{i,j}y_i\beta_{i,k}a_{j,k}
   \left(\Delta z_{ji,k}
      -\mathbf1_{\{U_{ji,k}>0\}}\Delta U_{ji,k}\right).
\]
The parenthesis is nonnegative and vanishes when the activity
bit is unchanged. Correct-label switches can offset wrong-label
switches. For an integer $N\ge1$ define
\[
 P_k=\frac1{\eta^2}\sum_{i,j}
    \max_{k\le t\le k+N}\beta_{i,t}\,
                   a_{j,k}^2(\Delta z_{ji,k})^2,\qquad
 P^{(n)}=\sum_{k<n}P_k .
\]
Only gates that actually move enter this test. The residual
in the maximum is on the trajectory. Width, lengths, horizon
and the step are fixed when evaluating the sums.

**Theorem.** Given $0<\rho\le1$, there are an integer $N$ and
positive $\delta,\eta_0$ depending only on the data, width and
$\rho$ with the following property. At $0<\eta\le\eta_0$ suppose
along an unbounded sequence of horizons $n$ that, with some
finite path-dependent $C_0$,
\[
   \sum_{k<n}S_k\le(1-\rho) E_n+C_0,\qquad
   \eta P^{(n)}\le \delta E_n+C_0 .                            \tag{1}
\]
Then $Q_\infty+E_\infty<\infty$. The two possibilities are as follows.

* On a bounded trajectory the surviving parameters converge
  to finite balanced zero-readout endpoints.
* On an unbounded trajectory every unbounded row has eventual
  strict readout sign.
  On that event there are unbounded rows of **both** signs,
  the probe logit tends to minus infinity and the eventual
  strict verdict is zero.

No upper bound is imposed on a parameter, gate or training
logit. For example, the second condition follows from
\[
   \eta a_{j,k}^2\sum_{i:\Delta z_{ji,k}\ne0}
             \max_{k\le t\le k+N}\beta_{i,t}\le\delta/B^2      \tag{2}
\]
on each row at all sufficiently late times, by
$|\Delta z_{ji,k}|\le B\eta\|a_{j,k}h_{j,k}\|$.
With permanently fixed masks the first condition is automatic
and the sum in (2) need only include active inputs. In general
(1) permits exceptions even to (2) and does not prescribe a
frequency of mask changes.

## 1. From residual differences to the actual direction of motion

At one step drop time subscripts and use primes for the
next vertex. As in the lagged proof, put
$J=\sum_i(\beta_i-\beta_i')(m_i'-m_i)$, where $m_i$ denotes
a signed margin. We have
\[
 4\sum_i(\sqrt{\beta_i'}-\sqrt{\beta_i})^2\le J
 =\eta(g-g')\cdot g+
       \sum_i y_i(\beta_i a'-\beta_i'a)\cdot\Delta z_i .
\]
In the last sum the change of readout costs at most
$C\eta^2\sqrt{q e}$, by the input norm bound. In the remaining
term use
$|\beta_i-\beta'_i|\le2\sqrt{\max(\beta_i,\beta_i')}
|\sqrt{\beta_i}-\sqrt{\beta_i'}|$. Cauchy–Schwarz over inputs
and rows bounds it by $C\eta\sqrt{J P_k}$. Thus for $\eta\le1$
\[
    J\le C\eta(q+q')+C\eta^2(e+P_k).                          \tag{3}
\]
This is a bound on residual changes using the direction taken
by the hidden update. Large activations at a stationary gate
are absent.

For $s<t<n$ with $t-s\le N$ use the terminal tangent
\[
 G_t-G_s\ge\eta g_t\cdot\sum_{s\le k<t}g_k+
       \sum_{k=s}^{t-1}\sum_i y_i\beta_{i,t}a_s\cdot\Delta z_{i,k}.
\]
Here $G$ is $\log 2$ minus loss. Dividing the last sum by
$\eta$, replace its coefficients by $\beta_{i,k}a_k$.
The result after replacement equals
$\sum_{s\le k<t}(e_k-S_k)$ by the exact hidden update. Define
$Q_*,E_*,P_*$ as the corresponding sums over this interval,
including $t$ for $Q_*$ only. The absolute replacement error is
at most
\[
 C_N\left(\eta\sqrt{Q_* E_*}
       +\sqrt{\eta P_*}\sqrt{Q_*+\eta(E_*+P_*)}\right).        \tag{4}
\]
Indeed replacing $a_s$ by $a_k$ first costs the first term by
the sum of at most $N$ readout increments. Bound
$\beta_{i,t}-\beta_{i,k}$ by the square-root difference
times twice the square root of the maximum used in $P_k$.
The square-root difference telescopes in at most $N$ steps
and its square is bounded by $C_N\eta(Q_*+\eta(E_*+P_*))$
by (3). Another Cauchy–Schwarz gives (4).

## 2. The horizon inequality

Sum over $0\le t<n$, $1\le h\le N$, with
$s=\max(0,t-h)$, and divide by $N(N+1)/2$. The same
[lag square identity](LAGGED-DEEP-GAIN.md#1-lagged-loss-comparisons)
costs at most $Q_n/N$ from the readout. Terms on the left
telescope to at most $\log2-G_0$ before division by $\eta$.
For the last $N$ hidden terms with incomplete multiplicity,
\[
 |e_k-S_k|\le \sum_{i,j}
    \beta_{i,k}|a_{j,k}\Delta z_{ji,k}|/\eta\le C\sqrt{P_k}.
\]
Their total cost is at most $C_N\sqrt{P^{(n)}}$. This estimate
avoids any bound on the readout at the terminal vertices.
Use Cauchy–Schwarz on the overlapping intervals in (4).
Writing $Q=Q_n$, $E=E_n$ and $P=P^{(n)}$, we obtain
\[
 E-\sum_{k<n} S_k\le
 \frac{\log 2-G_0}{\eta}+\frac QN+
 C_N\left(\sqrt P+\eta\sqrt{QE}+
             \sqrt{\eta P}\sqrt{Q+\eta(E+P)}\right).            \tag{5}
\]

The imbalance $I=\sum_j\|u_j\|^2-\|a\|^2$ gives
$Q=E+(I_0-I_n)/\eta^2$ by the exact simultaneous square identity.
For each row $I_j=\|u_j\|^2-a_j^2$,
\[
 I_j'\ge (1-\eta^2\|h_j\|^2)I_j
\]
since $g_j=u_j\cdot h_j$. At $\eta B<1$ each $I_j$ is bounded
below by $\min(0,I_{j,0})$. Thus $Q\le E+C_{\rm init}$,
where the constant can depend on the step.

If $E_n$ diverges, divide (5) by $E_n$ along the given horizons.
The incomplete endpoint term tends to zero at this **fixed**
step by (1). The resulting inequality is
\[
 \rho\le 1/N+C_N(\eta+\sqrt{\delta}\sqrt{1+\eta+\delta}).
\]
Choose $N>4/\rho$, then $\delta,\eta_0$ sufficiently small.
This is impossible. The bound on $Q_n$ now proves the first
assertion. No common finite bound on the constants $C_0$
or $C_{\rm init}$ over different trajectories was used.

## 3. A verdict on the unbounded part

In fact **$E_\infty<\infty$ alone** implies both conclusions of
this section, at every fixed $\eta>0$. To see this, suppose the
sum of $g_j^2$ on one row diverges. The exact row identity then
forces $I_j\to-\infty$, hence $|a_j|\to\infty$. Since $e_k\to0$
we have $\|h_j\|\to0$ and eventually $\eta\|h_j\|<1$ on this
row. The row inequality in §2 now bounds $I_j$ below, a
contradiction. Thus $Q_\infty<\infty$ too. At any row the
imbalance $I_j$ has finite absolute variation. On a bounded
trajectory all active residual masses of surviving rows are
bounded below by a positive trajectory constant.
Since $\|h_j\|\ge R_j/\sqrt2$, $E_\infty<\infty$ gives
square summability of each surviving readout. The
[endpoint argument](AVERAGED-LOSS-WITHOUT-A-CAP.md#5-from-square-sums-to-actual-convergence)
proves the bounded assertion.

Now take a row without eventual strict sign. At every zero
of its readout the hidden norm is bounded by the imbalance. Steps adjacent to a zero have bounded hidden increments as well.
At the two ends of every sign-changing step
its readout magnitude is bounded by the jump, hence uniformly
bounded. The hidden norm there is bounded too by the row
imbalance. On every interval of fixed nonzero sign the hidden movement has length
bounded by $\sqrt2 B$ times its net displacement. Indeed project
on the signed separator $(0,-1,1)$ with the pre-step sign,
which stays fixed. Thus the hidden vector and then the readout
are bounded on every such interval uniformly. This proves that
all unbounded rows have eventual sign.

On each unbounded row after the last sign change the same
projection estimate forces the oriented separator coordinate
$t_j=\operatorname{sgn}(a_j)(0,-1,1)\cdot u_j$ to increase
to infinity. Otherwise the hidden norm and by the imbalance the
readout would both be bounded. Thus $|a_j|\to\infty$ by the
imbalance. Since $e_k\to0$, every residual on an active input
of any unbounded row tends uniformly to zero when active.
In particular at late times such inputs have the correct
strict margin.

If all unbounded rows have one common sign, every example with
opposite label has margin bounded above by the bounded rows'
contributions. Its residual is bounded below. Eventually no
such example can be active on any unbounded row. Each unbounded
row then has hidden increments that are nonnegative combinations
of the finitely many training inputs. The sum of the coefficients
must diverge to make the row unbounded. Since all training inner
products are positive, every training gate on this row eventually
opens. This contradicts the absence of opposite-label activity.
Hence both signs must occur.

Here are details of the probe consequence. Put $h=\lceil L/2\rceil$,
$X=(1,h,0)$, $x_-=(1,h,1)$. For an unbounded row orient
$b=\operatorname{sgn}(a_j)u_j$, $t=(0,-1,1)\cdot b$.
Then $|b_0|\le t+O(1)$ since $|\Delta b_0|\le\Delta t$.
For every positive example $x=(1,p,c)$ and for $x_-$,
put $\lambda=(p+c)/h$. The
[tilted comparison](TILTED-PROBE-BARRIER-AND-LIVE-SWITCHING.md)
gives, eventually,
\[
 b\cdot(x-\lambda X)=(1-\lambda)b_0+c t\ge (5/16)\lambda t .
\]
Indeed $1/h\le\lambda\le4$. For $\lambda\le1$ use $c\ge1$.
For a positive input at $\lambda>1$ use $c\ge h\lambda/2+1/2$,
and for $x_-$ use $\lambda=1+1/h$ and $h\ge2$.

On a negative unbounded row let $w=u_j\cdot X$. If $w\le t/4$
then every positive training input is off by this comparison.
Consequently $\Delta w\ge\Delta t/L$ by the update on the
remaining inputs. Also $|\Delta w|+\Delta t\to0$ by finite
squared motion. For $d_0=1/(8L)$, eventually $w\ge d_0 t$.
Indeed below $t/4$ the difference $w-d_0t$ increases by at least
$(1/L-d_0)\Delta t$, which suffices if that regime lasts forever.
A step from above $t/4$ ends above $d_0 t'$ on the late tail.

Apply the comparison at $x_-$ with $\lambda=1+1/h$.
Each unbounded row's contribution at $x_-$ minus $\lambda$
times its contribution at $X$ is nonnegative by monotonicity
of the rectifier, with the orientation reversed on negative
rows. For every negative unbounded row the difference is at least
$|a_j|\lambda\min(w,5t/16)$, which tends to infinity.
The total logit at $x_-$ is bounded above, since when any
unbounded row is active there the eventual margin is positive,
and otherwise only the bounded rows contribute. Hence the logit
at $X$ tends to minus infinity.

This proves in particular that at any fixed positive step
**finite total squared hidden motion and unbounded parameters
imply the zero eventual verdict**. Only the deduction of finite
squared motion from (1) uses the small-step condition.
The bounded endpoint can still be a probe tie. Neither (1)
nor the almost-sure resolution of all ties is established for
the unrestricted Gaussian law.

## 4. Verification

Run `python -B verify_o8_movement_test.py` to check the
directional identity, both signs of switch error, lagged
comparisons and the grid inequalities on finite examples.
The replay tested 936 identities and 3,600 lag comparisons,
including 394 adverse and 131 beneficial switch contributions.
The passage to infinite time is analytic.

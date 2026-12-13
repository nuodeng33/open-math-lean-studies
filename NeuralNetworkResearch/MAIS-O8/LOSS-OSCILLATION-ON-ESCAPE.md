# O8 — bounded training logits force loss oscillation on width-two escape

Keep [the activation notation](DIVERGENT-SCALE-LOGITS.md)
with $P=\max Z_{ij}$, $A=\|a\|$, $f=Za$ and
$G=\log2-\text{training loss}$. Write $B=2L+1$.
Use positive diversity and width two.

**Theorem.** Fix a step $0<\eta<1/B^2$. Given
a finite bound $C$ on the Euclidean norm of the training
logits, there exists $\xi>0$ depending only on the data,
step and $C$ such that almost surely
\[
 P_n\to\infty,\quad \|f_n\|\le C\text{ eventually}
 \quad\Longrightarrow\quad
             \limsup_n G_n-\liminf_n G_n\ \ge\ \xi .        \tag{1}
\]
In particular bounded logits and convergent loss exclude
escape to infinite maximum activation almost surely. This
allows cancellations and does not bound $P_n A_n$.
For **any** fixed step the implication holds with the
extra hypothesis $A_n=o(P_n)$.

The first part of the proof is deterministic, including
at finite-time ties. The probabilistic step uses an
absolutely continuous initialization.

## 1. A scaled zero-output obstruction

Discard dead rows. We show that under bounded logits
there is no sequence of starts with
\[
                   S=A_k\to\infty,\qquad P_k=O(S).           \tag{2}
\]
Here the surviving rows must stay live. It suffices to
consider an infinite future after the last death. In fact
for fixed bounds on $\|f\|$ and $P_k/A_k$, the argument
also excludes arbitrarily long finite runs starting at
arbitrarily large $A_k$ with these bounds (the ratio is
needed only at the start) and no death during the run.

Suppose otherwise. Divide readouts, hidden displacements
and preactivations by $S$, and take subsequential limits
on every fixed finite forward horizon using diagonal
extraction. The initial scaled preactivations limit in
$[-\infty,C_0]$ for a finite $C_0$. The scaled readouts
and displacements are bounded on each such horizon by
iterating $A'\le A+\eta\sqrt2 P$ and
$P'\le P+\eta B^2 A$. Extract the actual masks and
residuals too. The limiting bits are still live in each
row at each time, and the residuals satisfy
$\omega_i\ge\beta_i\ge\beta_*>0$. A limiting tie may
have either activity bit. Negative infinite initial
evaluations remain inactive.

Use the same letters for the limiting variables, and
write $w_j$ for scaled displacements. The limit satisfies
\[
 \Delta a_j=\eta g_j,\quad g_j=\sum_i y_i\beta_i Z_{ij},
 \qquad \Delta w_j=\eta a_j h_j,\quad
 h_j=\sum_{i\ {\rm active\ on}\ j}y_i\beta_i x_i.
\]
Here $Z_{ij}$ is the rectified limiting evaluation.
Bounded actual logits give $Za=0$ at **every** vertex
after division by $S^2$. In particular $a\cdot g=0$,
so $A^2$ is nondecreasing with increments $\eta^2\|g\|^2$
and $A\ge1$.

**Signs.** On some tail each limiting coordinate has
one weak sign. At width one the nonzero readout has zero
activation column and cannot change. At width two a
strict same-sign pair forces both activation columns to
vanish. The same readouts then persist forever by
induction. In a strict opposite-sign pair the two columns
are nonnegative proportional, so both readout increments
have the same weak sign. They cannot cross to the other
opposite-sign quadrant in one step. On an axis the nonzero
coordinate has zero activation column, so it stays exactly
fixed in that step. Thus unless the same-sign case ever
occurs the original closed opposite-sign quadrant persists,
including through all axis visits.

**Movement.** Use finite hidden representatives in the
scaled system. For each row the vector of finite initial
evaluations belongs to the image of the corresponding
linear map, since this finite-dimensional image is closed.
Choose a realizing $u_j$ and update it by $\Delta w_j$.
Dropped evaluations are never used in masks or in logits.
This gives $u_j\cdot h_j=g_j$ exactly, including on active
ties. With $U$ the joint hidden norm and $d_j=\|u_j\|^2-a_j^2$,
\[
  (U')^2-U^2=\|\Delta u\|^2,\qquad
  d'_j=d_j+\eta^2(a_j^2\|h_j\|^2-g_j^2)
                       \ge(1-\eta^2\|h_j\|^2)d_j .           \tag{3}
\]
The first identity uses $a\cdot g=0$ and the second
inequality is Cauchy–Schwarz. Since $\eta B<1$,
$d_j$ stays above the minimum of its initial value and
zero. Hence $\max_j |a_j|\le U+C_1$.

Reset on the weak-sign tail. Put
\[
 R_{j,t}=\sum_{i\ {\rm active\ on}\ j}\beta_{i,t},\qquad
 T_n=\sum_{t<n,j}\eta |a_{j,t}| R_{j,t}.
\]
Then $T_n\to\infty$ since every row stays live and
$A\ge1$. Projecting each row's displacement onto its
signed separator $(0,-1,1)$ gives $U_n\ge T_n/2-U_0$,
using the joint norm at most two of the stacked
separators. But (3) and $\|h_j\|\le B R_j$ imply at
late vertices
\[
  U_{t+1}-U_t
  \le\frac{\eta B^2 (U_t+C_1)}{U_{t+1}+U_t}(T_{t+1}-T_t)
  \le(\eta B^2/2+o(1))(T_{t+1}-T_t).
\]
Summing from arbitrarily late resets gives
$\limsup U_n/T_n\le\eta B^2/2<1/2$, a contradiction.
This proves the obstruction (2). In particular
$P_n\to\infty$ forces $A_n=o(P_n)$ on every bounded-logit
trajectory of the specified width and step. Fixed dead
readouts do not change this conclusion.

## 2. Uniform gain in a region of two large singular values

In the rest of the proof the step can be arbitrary.
Take any fixed $\alpha\in(0,1)$. On a bounded-logit
trajectory with $P_n\to\infty$, start at a late vertex
$p$ with $S=P_p$ and $s_2(Z_p)\ge\alpha S$. Stop at the
first subsequent vertex leaving
\[
               S/2\le P_t\le2S,\qquad s_2(Z_t)\ge\alpha S/2.
\]
Such a stop exists. Before the stop $A_t\le2C/(\alpha S)$
by $f_t=Z_ta_t$, so each matrix step is $O(1/S)$
in norm. The stopping vertex itself has
$s_2\ge\alpha S/3$ for large $S$, and the same readout
bound with 3 replacing 2.

Apply [the full-rank block estimates](FULL-RANK-PASSAGES.md)
on the interval before the stop. All hypotheses used in
(3)–(6) there, **except for the conclusion $F_r=o(1)$**,
are local on this interval. In detail, the uniform product
bound there is $4C/\alpha$, the threshold $K$ is met for
large $S$, and the same concavity, gradient and initial
energy absorptions apply. No claim of logit convergence is
made here. Taking $r$ the last point of the block grid
before the stop, the geometric sum from (6) gives
\[
 \sum_{p\le t<r} A_t\le C_1 S\sqrt{F_r},\qquad
 c_1 F_r\le G_r-G_p+C_2D_r^2,\qquad
 F_r=\sum_{p\le t<r}A_t^2,\quad D_r=\|\Delta a_r\|.
\]
The omitted steps through the stop contribute $O(1/S)$
in total movement since their number is bounded.
We also have $D_r=O(1/S)$. But the stop requires
an activation change of at least
$\min(1/2,\alpha/2)S$ in Frobenius norm. Each step costs
at most $C_3 A_t$, so $F_r$ is bounded below by a
positive constant. Consequently
\[
                            G_r-G_p\ge \xi_\alpha>0           \tag{5}
\]
for every sufficiently late start of the indicated type,
with constants depending only on $\alpha,C$, data and step.

## 3. Assembling the probability statement

For the given $C$ take $\alpha$ smaller than the fixed
tolerance $\delta$ in the
[moving readout cone](MOVING-READOUT-DIRECTION.md#1-a-cone-at-the-first-of-two-states).
If $A=o(P)$ and $s_2(Z)<\alpha P$ throughout a tail,
all tests (3) there hold on that tail. Its probability
is zero by the finite-word proof there. Thus almost surely
there are arbitrarily late starts for §2 whenever
$P\to\infty$ with bounded logits and $A=o(P)$. Apply
(5) to obtain (1). Section 1 removes the readout condition
at the stated small steps. A countable union over integer
bounds $C$ suffices for the convergent-loss conclusion.

In particular, at those steps a bounded-logit escape of
positive probability would need repeated decreases of
improvement between the increases in §2. These estimates
do not rule out such decreases through nearly dependent
activation columns. They also do not decide the limit
of the strict probe probability.

## 4. Opposite margins at the same large full-rank vertices

In fact there are constants $\gamma,\rho>0$ depending on
the same parameters as in (1) such that on the indicated
escape outside the null set, arbitrarily late vertices
satisfy **all three** tests
\[
       s_2(Z)\ge \rho P,\qquad
       \min_i y_i f_i\le-\gamma,\qquad
       \max_i y_i f_i\ge\gamma .                             \tag{6}
\]
At the starts $p$ and grid ends $r$ of §2,
$A=O(1/S)$ and $D=O(1/S)$, so
\[
          \sum_i\beta_i y_i f_i=a\cdot g=O(1/S^2).
\]
Concavity at $f_p$ gives $G_p\ge a_p\cdot g_p$.
Consequently $G_r\ge\xi_\alpha/2$ for large $S$.
The improvement of a single margin is zero at zero
and has derivative between zero and one. Since the
weights sum to one, at least one margin is therefore
at least $\xi_\alpha/2$. Every residual is at least
$\beta_*>0$, so the positive part of the displayed
sum at $r$ is at least $\beta_* \xi_\alpha/2$.
The negative part must have magnitude at least
$\beta_* \xi_\alpha/4$ for late starts. Since
$\sum_i\beta_i\le1$, some margin is at most
$-\beta_* \xi_\alpha/4$. Finally $s_2(Z_r)\ge\alpha S/2$
and $P_r\le2S$ give the first test with $\rho=\alpha/4$.

In particular under the small-step hypothesis, bounded
logits and $\liminf_n\min_i y_i f_{i,n}\ge0$ almost
surely preclude $P_n\to\infty$. No loss convergence
assumption is needed for this consequence. Eventual
correctness with strict positive margins is included,
as are margins approaching zero through negative values.

# O8 — escape from one logarithmic training margin bound

Use the setting of [positive-margin escape](POSITIVE-MARGIN-ESCAPE.md),
with $L\ge4$, positive diversity, arbitrary fixed finite
width $m$ and any fixed step $\eta>0$. The norm of all
parameters $\Theta=(a,u)$ is $N$, the unit direction is
$\theta=\Theta/N$ and the signed training logits are
$F_i(\Theta)=y_i\sum_j a_j[u_j\cdot x_i]_+$. Define
\[
          \mu=\min_i F_i(\Theta),\qquad
          \psi=\mu/N^2,\qquad B=2L+1,\qquad
          \omega_*=\min_i\omega_i .
\]

**Theorem.** There is a finite threshold depending only on
the data, width and fixed step such that at any vertex above
this norm threshold the single test
\[
                         \mu\ge32\log N                       \tag{1}
\]
implies the conclusions of
[positive-margin escape](POSITIVE-MARGIN-ESCAPE.md)
and [the finite levels theorem](POSITIVE-MARGIN-LEVELS.md).
In particular all unbounded rows eventually have fixed
readout signs, both signs occur among them and the probe
logit tends to minus infinity. Also
$\min_i F_i(\Theta_k)=\log k+\log\log k+O(1)$.
There is no requirement on mask changes or readout zeros.

The bound in (1) is on all training inputs at the same
vertex. It allows an arbitrarily small normalized minimum
margin at entry. The coefficient $32$ is sufficient, with
no claim of optimality. The threshold is not evaluated
numerically.

## 1. A finite estimate for time-averaged hidden motion

Here is a version of
[the rank-three argument](GROWING-GAUSSIAN-BALLS.md#1-a-length-estimate-with-rank-in-place-of-gate-count)
that retains the full squared magnitude of the time average.
Use the fixed finite list of input vectors and a function
on $\mathbb R^3$
\[
        F(w)=\sum_i b_i[x_i\cdot w]_+,\qquad \sum_i|b_i|\le1 .
\]
For a sequence $w_0,\ldots,w_T$ with $T\ge1$ put
$d_t=w_{t+1}-w_t$, $G_t=\sum_{x_i\cdot w_t>0}b_i x_i$
and $\bar d=(w_T-w_0)/T$. For $0<\epsilon\le1$, if
$\|d_t-G_t\|\le\epsilon$ everywhere, then
\[
       F(w_T)-F(w_0)\ge T\|\bar d\|^2-
                                  C(\epsilon T+\epsilon^{-5}). \tag{2}
\]
The constant depends only on the inputs. There is no
lower bound on any step length or on the average motion.

Let $V$ be the span of all normals whose activation bits
change among the vertices, including the terminal one.
Let $j=\dim V$ and $P$ be projection onto $V^\perp$.
The projected gradients $P G_t$ are constant. The bound
on step lengths is $B_1=B+1$. If both endpoint distances
to $V^\perp$ are at most $\epsilon T$, then
\[
 \left|F(w_T)-F(w_0)-G_0\cdot P(w_T-w_0)\right|
                                      \le 2B\epsilon T .
\]
Indeed the changing terms vanish on the kernel, and the
other terms have a common linear expression at the two
endpoints. Subtract this same linear expression on the
two projected points without imposing any mask test there.
The two errors cost at most $B\epsilon T$ each by the
coefficient bound. Since $\|P(\bar d-G_0)\|\le\epsilon$
and $\|(I-P)\bar d\|\le2\epsilon$, the defect relative
to $T\|\bar d\|^2$ is at most $C_0\epsilon T$. This
includes $j=0$.

Prove a defect bound $(C_0+j)\epsilon T+D_j$ by induction
on rank and then on duration, taking $D_0=0$. Use a small
fixed $\alpha\in(0,1/4)$ depending only on the normals.
For $T\ge2/(\alpha\epsilon)$ take at both ends pieces
of length $n=\lfloor\alpha\epsilon T\rfloor$ steps.
If on each piece the changing normals span $V$, the two
endpoint distances above are at most $\epsilon T$.
Indeed each changed evaluation vanishes somewhere on
the polygonal piece and has absolute endpoint value at
most $B B_1 n$. A common bound for the norm of the
projection onto the span in terms of those evaluations
exists by the finitely many possible independent bases.
Choose $\alpha$ small enough for this implication.

Otherwise one piece has rank at most $j-1$. Its defect
plus that of the remaining interval bounds the whole
defect by convexity of the squared norm of the average
step. The lower rank saves $\epsilon n$ in the linear
term, paying $D_{j-1}$ whenever
$T\ge2D_{j-1}/(\alpha\epsilon^2)$. Take the $D_j$
nondecreasing in $j$. Below either duration threshold
the crude defect $(B B_1+B_1^2)T$ suffices, so we can
take $D_j=C_1(\epsilon^{-1}+\epsilon^{-2}D_{j-1})$,
with $C_1$ fixed. This gives $D_3=O(\epsilon^{-5})$
and proves (2).

## 2. A block with a frozen distribution of residuals

Use the quantities
\[
 P=-\log\sum_i\omega_i e^{-F_i(\Theta)},\qquad
 W=P/N^2,\qquad
 \beta_i=\frac{\omega_i}{1+\exp F_i(\Theta)},\quad
 R=\sum_i\beta_i .
\]
Then $\mu\le P\le\mu+\log(1/\omega_*)$.
Reset time at a state of large norm $N=N_0$ with
\[
             \mu\ge31\log N,\qquad 0<\psi\le
                            \psi_0:=\omega_* /(16\sqrt2).
                                                                  \tag{3}
\]
Variables without time subscripts refer to this first
vertex. Fix
\[
      T=\lceil N^{24}\rceil,\quad \epsilon=N^{-4},\quad
      \tau=\eta R,\quad \pi_i=\beta_i/R,\quad
      \Delta=N^2 T\tau=O_\eta(N^{-5}).
\]
Here $\Delta$ denotes a scalar tolerance. Use
$(a^t,u^t)=\Theta_t/N$, always dividing by the initial
norm, and write $(a,u)=(a^0,u^0)$ in the rest of this
section. Set
\[
             \bar\psi=\sum_i\pi_i F_i(\theta).
\]
In particular
\[
 0\le\bar\psi-\psi\le C/N^2,\qquad 0\le W-\psi\le C/N^2,
                                                                  \tag{4}
\]
since $\pi_i\le(2\omega_i/\omega_*)e^{-(F_i(\Theta)-\mu)}$
and $x e^{-x}\le1$ for $x\ge0$.

Throughout the $T$ steps, including the last vertex,
\[
 \|\Theta_t/N-\theta\|\le C T\tau,\quad
 |F_i(\Theta_t)-F_i(\Theta)|\le C\Delta,\qquad
                    \beta_{i,t}/\beta_i=1+O(\Delta).          \tag{5}
\]
To verify this use the first exit from the norm ball
$\|\Theta_t/N\|\le2$ or from the raw margin tolerances
$|F_i(\Theta_t)-F_i(\Theta)|\le1$. Up to the preceding
vertex the logistic residual ratios are at most $e$
by the logarithmic derivative bound. Thus every step
on this scale has norm at most $2e B\tau$, including
the entering step. For large $N$ this precludes the
norm exit. The margin estimate follows from the
$2B$-Lipschitz bound on that ball and homogeneity,
precluding the other exit. This also gives the last
estimate of (5). In particular all margins remain
positive on this block, so the radial identity makes
the norm nondecreasing.

Define
\[
\begin{gathered}
   g_j=\sum_i\pi_i y_i[u_j\cdot x_i]_+,\qquad
   h_{j,t}=\sum_{i:u_j^t\cdot x_i>0}\pi_i y_i x_i,\qquad
   \bar h_j=T^{-1}\sum_{t<T}h_{j,t},\\
               G=(g,(a_j\bar h_j)_j).
\end{gathered}
\]
The actual steps of $(a^t,u^t)$ divided by $\tau$
are $(g,(a_j h_{j,t})_j)+O(\Delta)$, uniformly in
the masks by (5). An input with any change of mask
on a row has initial normalized evaluation $O(T\tau)$
in absolute value there. Hence
\[
 g_j=u_j\cdot\bar h_j+O(T\tau),\qquad
 \theta\cdot G=2\bar\psi+O(T\tau),\qquad
              N_T^2/N^2=1+4\tau T\bar\psi+O(\tau T\Delta).
                                                                  \tag{6}
\]
For the last line square
$\Theta_T/N=\theta+\tau T(G+O(\Delta))$.

### Gain in the smooth minimum

Use the mean-value formula in the raw training logits.
On the segment of logits between the two endpoints the
derivative probabilities of $P$ are
$(1+O(\Delta+N^{-31}))\pi_i$, by (3), (5) and the
logistic formula. Expand the two endpoint products using
the initial normalized parameters. The product of the
readout and gate differences costs $O((\tau T)^2)$ in
normalized margins. Accordingly
\[
\begin{split}
 \frac{P_T-P}{N^2\tau T}
 &=\|g\|^2+
 \sum_j\frac{a_j}{\tau T}\sum_i\pi_i y_i
       \left([u_j^T\cdot x_i]_+-[u_j\cdot x_i]_+\right)
                       +O(\Delta+N^{-31})\\
 &\ge \|G\|^2-C N^{-4}.                                     \tag{7}
\end{split}
\]
For the inequality apply (2) separately to each row with
$w_t=u_j^t/\tau$ and coefficients $b_i=a_j\pi_i y_i$.
These have absolute sum at most one. By (5) the errors
in the steps of $w$ are $O(\Delta)\le\epsilon$ for
sufficiently large $N$. Their mean step is
$a_j\bar h_j+O(\Delta)$. The averaged error from (2)
is $C(\epsilon+\epsilon^{-5}/T)\le 2C N^{-4}$.
The argument uses the actual activation bits, including
at ties and near zero readouts.

### A lower bound for the transverse part

Fix a minimizing input $i$. Its probability $\pi_i$
is at least $\omega_*/2$. Some row $j$ contributes at
least $\psi/m$ to its normalized signed logit. Thus
$|a_j|\ge\psi/(mB)$ and $[u_j\cdot x_i]_+\ge\psi/m$.
By (3) and (5) this gate stays active throughout the
block. The label separator $(0,-1,1)$ gives
$\|\bar h_j\|\ge\omega_* /(2\sqrt2)$. By (4) we have
$\bar\psi\le\omega_* /(8\sqrt2)$ for large $N$.
Consequently
\[
\begin{split}
 &(a_j\bar h_j-2\bar\psi u_j)\cdot\bar h_j+
                   2\bar\psi(g_j-2\bar\psi a_j)\\
 &\hspace{15mm}=a_j(\|\bar h_j\|^2-4\bar\psi^2)+O(T\tau).
\end{split}
\]
The absolute value is at least a fixed positive multiple
of $\psi$. By Cauchy–Schwarz
$\|G-2\bar\psi\theta\|\ge c\psi$. Expand this square
using (6) to get
\[
                 \|G\|^2\ge4\bar\psi^2+c^2\psi^2-O(T\tau).
\]
Use (6)–(7) to compare the normalized values of $P$:
\[
  \frac{N_T^2}{N^2}\frac{W_T-W}{\tau T}
        \ge c^2\psi^2+4\bar\psi(\bar\psi-W)-C N^{-4}>0 .     \tag{8}
\]
The last inequality holds uniformly under (3) at large
$N$. In fact $\psi N^2\ge31\log N$, so $N^{-4}=o(\psi^2)$
and $\bar\psi|\bar\psi-W|=O(\psi/N^2)=o(\psi^2)$ by (4).

## 3. Iteration

Choose the threshold in (1) large enough for all these
bounds and the escape theorem with $\delta=\psi_0$.
At a block start with $\psi\ge\psi_0$ that theorem
applies. Otherwise perform the block just proved.
To see that it can be repeated, write $N_{\rm in}$
for the norm at (1). At each later block start of norm
$N$ the nondecrease of $W$ at these times gives
\[
       P\ge 32(\log N_{\rm in})N^2/N_{\rm in}^2
                                                   \ge32\log N
\]
since $\log x/x^2$ decreases for large $x$. Thus
$\mu\ge P-\log(1/\omega_*)\ge31\log N$.
This closes the induction, while positive margins
at intermediate vertices ensure monotonicity of the norm.

If blocks continue forever, the norm diverges. Otherwise
all raw margins would be bounded above, $R$ bounded
below, and $\mu$ bounded away from zero by (3), (5),
contradicting the exact increase
$N_{k+1}^2-N_k^2\ge4\eta R_k\mu_k$.
Each block is finite and at the block starts
$\psi\ge W_{\rm in}-O(N^{-2})$ with $W_{\rm in}>0$.
Hence the subsequence criterion of the escape theorem
applies in this case too. This proves the result
without a uniform lower bound on the normalized
margin at the initial vertex.

## 4. Checks

Run `python -B verify_o8_logarithmic_margin_entry.py`.
The exact checks used 320 constructed perturbed gradient
paths realizing all four switching ranks in dimension
three, 2,159 splits of the time-averaged steps, 15
rank-error comparisons and 30 normalized increment
identities. They check algebra and scaling, not the
unknown sufficient initial norm.

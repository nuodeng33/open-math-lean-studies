# O8 — making the one-live step threshold effective

This note gives a finite proof of the block estimate (17) of
[the reversal-endpoint argument](REVERSAL-ENDPOINTS.md). It replaces
the compactness estimate there and uses the finite drift argument in
[the curvature window](REVERSAL-CURVATURE-WINDOW.md) in place of
the second compactness estimate. The resulting steps are extremely
small. No reasonable simulation scale is implied.

Use the notation of the endpoint argument, including $R,h,g,A,B,r,\ell$,
the high-state constants ending with $M_0$, and the potential $V$.
All choices below depend only on the training data. In place of (12)
choose
\[
 p_0=1/(16B),\quad
 0<\mu\le\min\{\ell p_0/(256M_0^2),\,r/256\},\quad
 \Gamma=\mu p_0/(2M_0^2),\qquad
 K\ge1,\quad J_0/K<\Gamma/8,\quad J_0=2B^2+1.
\]
In particular $4\mu^2/\ell\le\Gamma/32$. The proofs of (13)–(16)
and (18) work for these $K,\mu$ without further changes.
Define $\nu=\kappa=\Gamma/(32B)$.

## A finite estimate for a block with almost constant readout

Let $S=\sum R_i$ over the steps of a live block, $M=\max A_i>0$
over its pre-step states. Temporarily assume the sign $s$ is fixed,
$1/2\le A_i/M\le1$, and along each hidden step (with its pre-step
readout) the coefficients satisfy
\[
 \sum_j B\,|(A_i/M)\beta_j-\beta_j^{\,0}|\le\nu,             \tag{A}
\]
where $\beta_j^{\,0}$ denotes the actual block-start residual.
Write $x_j$ for training inputs and use **untranslated** vertices
$z_i=u_i/(\eta M)$, with step durations $\tau_i=R_i$.
Velocity is $w_i=s(A_i/M)h_i/R_i$, with norm at most $B$ and
projection on $sv/\sqrt2$ at least $1/(2\sqrt2)$. Freeze the
piecewise-linear function
\[
 F(z)=\sum_j s y_j\beta_j^{\,0}[x_j\cdot z]_+ .
\]
Since each displacement has length at most $BR_i$, integration
along the hidden steps gives
\[
 \left|\sum_i J_i/(\eta M^2)-\Delta F\right|\le B\nu S.       \tag{B}
\]
Call a step light if $R_i<r$ and let $S_l$ denote total light time.
On any subinterval define the additive gain
$Y=\Delta F+(\mu/M_0^2)S_l$.

We claim $Y\ge\Gamma S-C_N$ with $N=L^2$ and a computable $C_N$.
Here and in the induction $S,S_l$ refer to the interval considered.
For any set of allowed changing gates use the projection $P$ and
common norm constant $K_{\rm geom}$ of the curvature-window proof.
For an empty set take $P=I$. With $M_i$ the mask at a vertex,
\[
 h_* =P\sum_{j\in M_i}s y_j\beta_j^{\,0} x_j
\]
is the same at all vertices. If both endpoints have distance at most
$\kappa S$ from the common kernel, then
\[
 \Delta F\ge h_*\cdot P\Delta z-2B\kappa S,\qquad
 \|P\Delta z\|\ge (1/(2\sqrt2)-2\kappa)S.
\]
By (A), at each pre-step vertex
$\|h_*-R_i Pw_i\|\le\nu$.
Thus $h_*\cdot Pw_i\ge R_i\|Pw_i\|^2-B\nu$, without division by
a small residual. If $S_l\le p_0 S$, the projected displacement
from the heavy steps has norm at least $S/4$, by subtracting at most
$Bp_0 S$. Cauchy–Schwarz gives
$\sum_{\rm heavy}R_i\|Pw_i\|^2\ge S/16$. Consequently
\[
 Y/S\ge
 \begin{cases}
 r/16-B\nu-2B\kappa,& S_l\le p_0 S,\\
 \mu p_0/M_0^2-B\nu-2B\kappa,& S_l>p_0 S.
 \end{cases}
\]
Both are at least $3\Gamma/2$. This proves the estimate whenever
the endpoints are close to the kernel, including the fixed-mask case.

Put $\alpha=\min(1/4,\kappa/(K_{\rm geom} B^2))$,
$\Delta=\Gamma/(2N)$, $c_j=3\Gamma/2-j\Delta$, $C_0=0$, and for
$j=1,\ldots,N$ take
\[
 D_j=\max\{4/\alpha,2C_{j-1}/(\alpha\Delta)\},\qquad
 C_j=(B^2+c_j)D_j .
\]
With $j$ gates allowed to vary the bound is $Y\ge c_j S-C_j$.
Indeed if $S\le D_j$ use the Lipschitz bound. Otherwise the prefix
and suffix of time lengths between $\alpha S/2$ and $\alpha S$
exist since each step has duration at most one. If every allowed
gate changes in both, the endpoint condition follows by the speed
bound. Otherwise one end piece has one fewer varying gate and its
additive error $C_{j-1}$ is absorbed by the difference of slopes
$\Delta$ times its duration. Use strong induction on the number of
steps on the remainder, exactly as in the finite drift argument.
This proves the claim.

## Closing the estimate without a limiting trajectory

Choose an integer $T\ge\max(1,4C_N/\Gamma)$ and set
\[
 \Lambda=J_0+KB^2+4K^2\mu^2/\ell,\qquad
 \sigma_0=4\Lambda(T+1)(\eta/(K\mu)+\eta^2).
\]
Here $\sigma_0$ is an error tolerance, independent of the Gaussian
scale. In addition to (7), (13) and (22) of the endpoint argument,
impose
\[
 \sigma_0<1/4,\qquad
 B(3\sigma_0+B^2\eta M_0^2(T+1)/4)\le\nu.                  \tag{C}
\]
Suppose (17) fails on a block with $T\le S\le T+1$ and all pre-step
magnitudes at most $M_0$. As in (18), $M>0$, and
\[
 \tfrac14\sum g_i^2+2K\mu\sum(a_i g_i)_+\le\Lambda M^2S .
\]
For the negative part use
$2K\mu(a_i g_i)_-\le g_i^2/4+4K^2\mu^2 A_i^2 R_i/\ell$.
Thus $\sum|a_i g_i|\le2\Lambda M^2 S/(K\mu)$.
The total variation of $a^2$ is at most $\sigma_0 M^2$ and each
readout increment has square at most $\sigma_0 M^2$. The sign is
therefore fixed and $1-\sigma_0\le A_i/M\le1$ at all pre-step
states. At a fixed gate the sigmoid varies by at most the change
in $\log A$, here at most $2\sigma_0$. At a fixed readout the
hidden displacement changes each sigmoid by at most
$B^2\eta M_0^2 S/4$. Including the factor $A_i/M$ gives (A)
by (C), since the weights sum to one.

On light steps all active labels are correct and their absolute
logits exceed one. Thus $a_i g_i\ge R_i$ there. Apply the preceding
negative-part estimate and (B) to the left side of (18), then
divide by $K M^2$. The result is bounded below by
\[
 \Delta F-B\nu S+\frac{2\mu}{M_0^2}S_l
       -\frac{4\mu^2}{\ell}S
 \ \ge\ \Gamma S-C_N-(\Gamma/32+\Gamma/32)S
 \ >\ J_0 S/K .
\]
This contradicts (18) and establishes (17).

Sections 4 and 5 of the endpoint argument now give convergence and
$\|u_\infty\|^2\le\|u_0\|^2+1$. Use the finite curvature-window
proof in place of its Section 6. Thus one may take any sufficiently
small positive step satisfying the displayed restrictions here, (7),
(13), (22), the finite window restrictions, $\eta B<1$ and
$\eta\le1/(512 B^3)$. All upper tests are monotone under decreasing
the step. For rational positive diversity one can choose strict
rational bounds on the constants in the indicated order and halve
the step until all tests pass. In particular no compactness modulus
or information about the initialization is needed. A simple bound
$K_{\rm geom}=3\sqrt3 B^2$ suffices: select at most three independent
rows spanning the chosen subset. The product of their positive
singular values is at least one by the integer Gram determinant.
Each is at most $\sqrt3 B$, giving the stated bound by applying
the estimate to just those rows.

## A diversity-sensitive probability bound

Put $\pi_-=\varepsilon(L-1)/(2L)$, the training mass of negative
labels. At the limiting balanced point write
$Z_i=[u_\infty\cdot x_i]_+$. Then
\[
 \sum_i\omega_i Z_i^2\le B\|u_\infty\|\sum_i\omega_i Z_i
 =2B\|u_\infty\|\sum_{y_i<0}\omega_i Z_i
 \le2\pi_- B^2\|u_\infty\|^2.
\]
Consequently any infinitely reversing width-one trajectory off
finite-time zeros requires
\[
 \|u_0\|^2\ge R_*=\frac{2(1-\eta^2B^2)}{\eta\pi_- B^2}-1.
\]
For the original Gaussian initialization its probability is at most
$\Pr(\chi_3^2\ge R_*/\sigma^2)\le 2^{3/2}\exp(-R_*/(4\sigma^2))$.
At $L=4$ the same upper bound applies to the gap between the limsup
of the positive-probe probability and the finite-death contribution,
by [the restricted verdict](ALL-DIVERSITY-ORIGIN-MASKS.md). The
step restrictions depend on diversity. A nonzero upper bound for
the exceptional probability does not settle convergence at a fixed
step.

## Exact parameter replay

Run `python -B verify_o8_effective_step.py`. It replaces $r$ by the
smaller rational $\min\omega_i/4$ in sufficient bounds, uses
$\log 2<1$ and $K_{\rm geom}\le6B^2$, and searches a sparse sequence
of dyadic steps. At $L=4$ each of $\varepsilon=1/50,1/5,1$ passed
with $\eta=2^{-32768}$ and hence all smaller positive steps. This
very small step is only a witness to effectivity. No optimal or
practical threshold is claimed. An independent AI proof review
checked the block inequality, the choice of constants and the
Gaussian bound. The script checks inequalities rather than time
evolution. No end-to-end formalization is claimed.

# O8 — a fixed share of readout energy near rank deficiency

Use positive diversity, any finite width, any fixed
step $\eta>0$ and [the simultaneous notation](FULL-RANK-PASSAGES.md).
Start after the last death and keep only surviving rows.
Assume at least one survivor. Put $A_t=\|a_t\|$,
$D_t=\|\Delta a_t\|$, $f_t=Z_t a_t$, and let
$s_t=\inf_{\|b\|=1}\|Z_t b\|$ include a zero singular
value in the case of a kernel.

**Theorem.** Suppose $\sup_t\|f_t\|\le C$. There are
$K,C_1>0$ depending only on $C$, step, width and data
such that at every horizon
\[
          \sum_{t=0}^T A_t^2\le C_1\left(
                      1+\sum_{0\le t\le T:\,s_t<K} A_t^2\right).
                                                               \tag{1}
\]
This is an absolute threshold for the training activation
matrix. On an unbounded trajectory the sum on the left
diverges, so a positive lower fraction of the readout
energy must occur below that threshold. No bound on $P A$,
mask changes or losses between successive iterations is
assumed, apart from the stated logit bound at vertices.

## 1. A logit difference estimate

Write $r_t=\nabla G(f_t)$ and $g_t=Z_t^\top r_t$.
The logistic curvature on the compact range is bounded
below by a positive constant. When $A_t,A_{t+1}\le1$,
dropping $t$ and using primes at $t+1$ gives
\[
 \begin{aligned}
 c_0\|\Delta f\|^2
 &\le (r-r')\cdot\Delta f\\
 &= (g-g')\cdot\Delta a
        +r'\cdot(\Delta Z)\Delta a
        +(r-r')\cdot(\Delta Z)a'.
 \end{aligned}
\]
Here $\Delta f=Z\Delta a+(\Delta Z)a'$.
Use $\|\Delta Z\|\le C_2 A$, $\|\Delta r\|\le C_3\|\Delta f\|$,
$\|r'\|\le1$, and $\|g\|=D/\eta$. The middle term costs
$C_2 A D$ and the last costs $C_4 A\|\Delta f\|$.
Absorb half the left side by Young's inequality. Thus
\[
       \|\Delta f_t\|^2\le C_5(A_t^2+D_t^2+D_{t+1}^2).         \tag{2}
\]
The same bound up to a constant holds for both
$\|Z_t\Delta a_t\|^2$ and $\|Z_{t+1}\Delta a_t\|^2$,
by subtracting $(\Delta Z_t)a_{t+1}$ or $(\Delta Z_t)a_t$.

## 2. A gain estimate allowing exceptional amplitudes

For a threshold $K$ to be set later write
$B_t=A_t^2\mathbf1_{\{s_t<K\}}$. For some fixed $N\ge2$,
$c>0,C_6<\infty$ and all sufficiently large $K$,
every block $[n,e]$ of $N$ steps satisfies
\[
 G(f_e)-G(f_n)\ge c\sum_{t=n}^{e-1}A_t^2
                -C_6\left(\sum_{t=n}^e D_t^2+
                                  \sum_{t=n}^{e-1}B_t\right). \tag{3}
\]
Use [the fixed block proof](FULL-RANK-PASSAGES.md#1-a-fixed-block-of-steps)
with $M=\max_{n\le t<e} A_t$. Its concavity inequality
(4), including the crude bound $O_{\eta,N}(M^2)$ for
the hidden term, uses no activation bound. If
$\sum_n^e D_t^2\ge\delta^2 M^2$ this proves (3).
In the other case, if $M\le\zeta$ with $\zeta$
sufficiently small, then all $A_n,\ldots,A_e\le1$.
Equation (2) gives $O_{\eta,N,C}(M)$ variation of all
residuals through the block. Consequently on scaling
$u_j$ by $1/(\eta M)$ the step error from the frozen
coefficients $y_i\beta_{i,e}a_{j,n}/M$ is
$O_{\eta,N,C}(\delta+\zeta)$. The same row keeps
magnitude at least $M/(2\sqrt m)$ with fixed sign and
is live throughout. Choose the rank-three tolerance
and $N$ as in that proof, then $\delta,\zeta$ small
enough. This gives (3) on these blocks. Finally if
$M>\zeta$, a maximizing vertex has $s_t\le C/M<K$
once $K>C/\zeta$, so the crude $O_{\eta,N}(M^2)$ cost
is charged to $B_t$ there. All constants in (3) can
be fixed independently of further increases of $K$.

## 3. Absorption and endpoints

Fix $\gamma>0$ sufficiently small relative to (3).
Increasing $K$ if necessary, at every time
\[
 D_t^2\le\gamma(A_t^2+D_{t+1}^2)+4(B_t+B_{t+1}).             \tag{4}
\]
If the larger endpoint amplitude exceeds one then that
vertex has $s<K$ for $K>C$, and $D_t$ is at most twice
that amplitude. If both vertices have $s<K$ there is
again nothing to prove. Otherwise use (2) for the endpoint
matrix with $s\ge K$, giving
$K^2 D_t^2\le C_7(A_t^2+D_t^2+D_{t+1}^2)$, and absorb.

For $T\ge N+1$ let $e$ be the largest multiple of $N$
at most $T-1$. Sum (4) through $e-1$ to obtain
\[
  \sum_{t=0}^e D_t^2\le 2\gamma\sum_{t<e}A_t^2+
                         16\sum_{t\le e} B_t+2D_e^2
\]
for $\gamma\le1/2$. Since $A_t^2\le (C/K)^2+B_t$,
$D_e^2$ costs a constant plus $2(B_e+B_{e+1})$.
Now sum (3) on consecutive blocks through $e$, charging
each $D_t^2$ at most twice. The gain is bounded above
on the compact logit range. Absorb the term with
$\gamma$ and use the same bound on $A_t^2$ for at most
$N+1$ remaining terms. This proves (1), with the short
horizons included by increasing the constant.

Finally if $\sum A_t^2$ were finite, then
$\sum\|\Delta u_t\|^2$ would be finite. The exact
identity
\[
 \Delta(\|u\|^2-A^2)=\|\Delta u\|^2-\|\Delta a\|^2
\]
would bound all parameters. This proves the stated
consequence. In the [width-two escape test](LOSS-OSCILLATION-ON-ESCAPE.md)
the arbitrarily late full-rank passages therefore
coexist, on any exceptional bounded-logit escape outside
the null set, with large cumulative energy at absolute
smallest singular value below $K$. The estimate alone
does not bound the number of transitions between them.

## 4. Checks

Run `python -B verify_o8_rank_energy.py` with mpmath.
It checks the scaled zero-output sign and imbalance
identities on 4,928 rational one-input steps, the endpoint
multiplicities on 835 block partitions, and both expansions
of the logit increment and its curvature pairing on 60
actual grid steps at 100 digits. These are checks of
finite identities only. They do not compute the uniform
constants in (1) or determine the selection probability.

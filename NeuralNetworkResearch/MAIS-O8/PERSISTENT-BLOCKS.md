# O8 — removing the weak running charge on persistent blocks

Use [the quadratic block theorem](QUADRATIC-BLOCK-COST.md).
Write $\mathcal X,\mathcal Y,D_I$ as there, using $I$
for a chosen block so we can reserve $J$ for a scale.
In particular the height test off chosen blocks is
$z^->\delta|a_l|$. All assumptions about two infinitely
reversing survivors and sufficiently small fixed step
are retained. Write $f_{h,k}=|a_{h,k}|R_{h,k}$ and
use $z_{h,k}$ in this note exclusively for the
[recently deactivated correct-gate charge](RESIDUAL-PERSISTENCE.md),
not for an activation. On a horizon $[0,T)$ put
\[
 J=\left\lfloor\tfrac12\log_2(1/\eta)\right\rfloor,\quad
 M=2^J,\qquad
 Z_*=\sum_{h,k} z_{h,k}^2
                  \mathbf1_{\{z_{h,k}>\sqrt{J+1}\,f_{h,k}\}} .
\]
Only recent closures with residual large compared to
the still active residual of that **same** row enter
$Z_*$. In particular every weak row on $\mathcal X$
has $R_l\ge\omega_*/2$ and cannot enter $Z_*$
for sufficiently small step.

Fix $0<\lambda\le\omega_*/8$. Extend residuals by
zero off the horizon. Call $(h,k)$ persistent if
either of the two averages
\[
        \frac{1}{M+1}\sum_{i=0}^M R_{h,k\pm i}
\]
is at least $\lambda$. The sign is fixed throughout
the sum. Put $\mathcal P$ equal to the set of
persistent pairs. This is a finite-horizon condition,
including at both ends of the horizon.

**Theorem.** With $\mathcal U$ the union of the chosen
blocks, for all sufficiently small fixed steps
depending on the data, cutoffs and $\lambda$,
\[
 \begin{split}
 \max_{k\le T}N_k^2+\sum_{k<T} S_k
 &\le C_{\rm init}
   + C\eta\sum_I D_I
   + C\eta^2\sum_{k\notin\mathcal U,\ 0\le k<T}
                  \mathcal E_k\mathbf1_{\mathcal Y_k}\\
 &\quad + C\eta^2\left(
      \sum_{\substack{k\in\mathcal U,\ h\\(h,k)\notin\mathcal P}}
                     a_{h,k}^2 R_{h,k}
                   +\frac{Z_*}{(J+1)^2}\right).              \tag{1}
 \end{split}
\]
Thus even the strong running term is unnecessary at
persistent row-times. If each chosen block has length
at least $M+1$, only **strong** running terms can
remain on the blocks. Indeed the same row is weak
on all pre-steps of such a block by
[the scalar product test](CLIPPED-GATE-DRAWDOWNS.md).
One of the two windows contains at least half its
steps in the block, where the weak residual is at
least $\omega_*/2$ by a negative exclusive margin.
This holds at the very first and last pre-steps too.

## Proof

Let $A_M$ be the backward average in the persistence
estimate. At a persistent pair witnessed by the
backward window,
\[
     \lambda |a_{h,k}|
       \le A_M f_h(k)+\eta\sum_{i=k-M}^k|g_{h,i}| ,
\]
using the readout update and $R_{h,i}\le1$. Use
$g=0$ outside the horizon, omitting all terms with
zero residual in the initial comparison. In a forward
window use the same right side evaluated at $k+M$.
Square and sum, allowing both directions:
\[
 \sum_{(h,k)\in\mathcal P} a_{h,k}^2 R_{h,k}
     \le 4\lambda^{-2}\left(\|A_M f\|_2^2+
                         \eta^2(M+1)^2 Q\right),              \tag{2}
\]
where $Q=\sum_k\|g_k\|^2$. This uses only contraction
in squared norm by a normalized finite average.

Write $D_2=\sum_{h,k} f_{h,k}^2$. We have
$Q\le C_{\rm init}+B^2D_2$ by the imbalance identity,
$Z_2=\sum z_{h,k}^2\le(J+1)D_2+Z_*$ and
$\eta^2(M+1)^2\le4\eta$. Consequently (2) and
[(2) of the persistence estimate](RESIDUAL-PERSISTENCE.md)
bound the left side of (2) by
\[
 C_{\rm init} + C_{L,\lambda}
     \left((\eta+(J+1)^{-1/2})D_2+
                               \frac{\sqrt{D_2Z_*}}{J+1}\right).
\]
For any fixed $\epsilon>0$, use the elementary product
inequality and then sufficiently small step to get
\[
 C_{\rm init}+\epsilon D_2+
                    C_{L,\lambda,\epsilon} Z_* /(J+1)^2 .     \tag{3}
\]
The initial constant remains independent of horizon
and block choices.

Apply the original quadratic block estimate on this
same horizon and bound its persistent running terms
by (3), with their multiplier $C_{\rm block}\eta^2$.
The separator gives
$\|\Delta u_{h,k}\|^2\ge\eta^2 f_{h,k}^2/2$.
Choose $\epsilon<1/(4C_{\rm block})$ and absorb
the resulting term into $\sum S_k$. This proves (1).
The horizon dependence of $\mathcal P$ and $Z_*$
does not enter any restart or level argument, since
(3) is applied **after** the original global estimate.

A uniform bound for the nonconstant terms in (1)
still gives convergence to a balanced finite endpoint.
The estimate can also be used when only the running
cost on a selected subset of persistent pairs needs
to be removed. It incurs an additional charge for
recent closures anywhere on the trajectory. It does
not control their accumulation, large readout
drawdowns or sparse residuals on the strong row.

Run `python -B verify_o8_persistent_blocks.py`
for the finite window, threshold and endpoint checks.
The replay passed 17,318 persistent directions, 2,772
covered block steps and 300 threshold splits.

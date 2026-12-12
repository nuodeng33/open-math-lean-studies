# O8 — a correct gate can close at vanishing squared speed

Use the positive-diversity logistic grid and the quantities
$D_2,D_2^-,Z_2$ of [residual persistence](RESIDUAL-PERSISTENCE.md).
At any fixed $L\ge4$, positive diversity and $\eta>0$,
there are two-row trajectories on which a single step
**increases** training loss by an amount bounded away
from zero although the squared speeds at the two
consecutive states tend to zero. The closure charge
at the second state tends to infinity. The construction
has no infinite-reversal requirement.

Take $i=(L-1,L)$ and $k=(L,L-1)$, with labels $+1,-1$,
respectively. Let $\lambda\downarrow0$ with
$\lambda<\omega_k/2$, $A=\lambda^{-3/4}$,
$C=x_i\cdot x_k>0$ and $D=\|x_k\|^2$.
Start at readouts $A,-A$ with preactivations
\[
 \begin{array}{ll}
 U_{1i}=\eta A\lambda C/2,&U_{1k}=2\eta A\lambda D,\\
 U_{2i}=-1,&U_{2k}=U_{1k}+A^{-1}\log(\omega_k/\lambda-1).
 \end{array}                                                   \tag{1}
\]
These values have affine realizations with all other
training preactivations less than $-1$. For each row
interpolate the two values by an affine function of $p$,
then add $H(p+c-2L+1)$. Exactly $i,k$ attain the
maximum $p+c=2L-1$ on the training grid. All interpolants
are bounded for small $\lambda$, so one sufficiently
large fixed $H$ suffices.

Initially $m_i=\eta C\lambda^{-1/2}/2$ and
$m_k=\log(\omega_k/\lambda-1)$. Thus $\beta_k=\lambda$
and $\beta_i$ decays faster than any power of $\lambda$.
All other inputs are inactive. Readout increments are
$O(\lambda^{5/4})$ since the active heights are
$O(\lambda^{1/4})$. The hidden updates are
\[
       \Delta u_1=\eta A(\beta_i x_i-\lambda x_k),
       \qquad \Delta u_2=\eta A\lambda x_k .
\]
Both are $O(\lambda^{1/4})$. Consequently
\[
   U'_{1i}=-\eta A\lambda C/2+o(A\lambda)<0,\qquad
   U'_{1k}=\eta A\lambda D+o(A\lambda)>0 .
\]
The second row stays inactive at $i$ and increases at
$k$, while all other training gates stay off.
In particular both rows remain live. Now $m'_i=0$ and
\[
          m'_k=m_k+2\eta A^2\lambda D+o(1)\longrightarrow+\infty .
\]
Here the absolute error from the changed readouts is
$O(\lambda^{3/2})$, and $A^2\beta_i\to0$.
Thus the training loss change tends to
$\omega_i\log2>0$.

At the second state the only active input is $k$
on both rows, with $\beta'_k=o(\lambda)$.
Over these two pre-steps $D_2=O(\lambda^{1/2})$,
$D_2^-\sim\lambda^{1/2}$ and $Q=O(\lambda^{5/2})$.
For any lookback of at least one step
$Z_2\ge(|a'_1|\omega_i/2)^2\to\infty$ from the
correct closure at $i$. In particular a uniform bound
on this single loss increase by a fixed multiple of
$D_2+Q$ over the two states is impossible. Nor can
one bound $Z_2$ locally by a fixed multiple of $D_2$.
The initial gates are strict, as are the post-step
ones. For a sufficiently small fixed $\lambda$ any
strict finite inequalities with slack persist on an
open set of positive Gaussian probability.

Independent AI review proposed this example. Run
`python -B verify_o8_correct_closure.py` for high-precision
checks at finite parameter values. All 72 cases passed
at 90 decimal digits of working precision. The example leaves
a global bound over a long trajectory open, and does
not demonstrate a failure of convergence in probability.

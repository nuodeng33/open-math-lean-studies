# O8 — a bounded hidden row and an unrestricted partner

Use the simultaneous two-row coin-line iteration with $L\ge4$,
$0<\varepsilon\le1$, input norms at most $B=2L+1$, labels $y_i$
and positive weights $\omega_i$ of sum one. Put
\[
\begin{gathered}
 U_{hi}=u_h\cdot x_i,\quad z_{hi}=[U_{hi}]_+,\quad
 m_i=y_i\sum_h a_h z_{hi},\quad
 \beta_i=\omega_i/(1+\exp m_i),\qquad R_h=\sum_{z_{hi}>0}\beta_i,\\
 g_h=\sum_i y_i\beta_i z_{hi},\quad q=\|g\|^2,\quad
 d_h=a_h^2 R_h,\quad d=\sum_h d_h,\quad
 e=\sum_h a_h^2\left(\sum_{z_{hi}>0,\ z_{hi}\ge\gamma |a_h|}
                                             \beta_i\right)^2,\\
 \Delta a_h=\eta g_h,\qquad
 \Delta u_h=\eta a_h\sum_{z_{hi}>0} y_i\beta_i x_i .
\end{gathered}
\]
Call a gate in the inner sum in $e$ deep. A row with any deep
gate at margin at most a fixed data constant $C_0$ satisfies
$a_h^2\le C e$ at that step, where $C$ can depend on $C_0$.
In particular this holds on a marked row, defined using $C_0=1$.

**Theorem.** Let $H\ge1$. Assume $A=\|a\|\le H$ and
$\|u_j\|\le D_0 H$ on a given row $j$ at all vertices,
for a fixed $D_0\ge1$. Write $l$ for the other row. Suppose
\[
                   Z=\max_i z_{li}>D_1 H                 \tag{1}
\]
on all pre-steps with a sufficiently large fixed constant
$D_1$. This is a **lower** bound. For a sufficiently small
fixed $c_\gamma>0$ put $\gamma=c_\gamma H^{-4}$. Define
\[
 \mathcal D_h=\eta\sum d_h,\quad \mathcal D=\sum_h\mathcal D_h,
 \qquad
 \mathcal B_\xi=\eta\sum(\xi q+e/\xi),\qquad 0<\xi\le1.
\]
All sums are over the pre-steps of a finite segment. For
$0<\eta\le c\xi H^{-4}$ we have
\[
              \mathcal D\le C H^2+C H^4\mathcal B_\xi.  \tag{2}
\]
Constants can depend on $D_0$ and the grid and weights, but
not on $\xi,H$ or any upper bound for row $l$. We allow arbitrary
mask changes and readout sign changes. We assume no finite-time
readout zeros. The complementary case where the two rows have
polynomially bounded positive heights will be treated separately.

## 1. The trial segment

Fix a large constant $K\ge1$ and a small constant $\kappa>0$.
Put $C_j=B D_0$, $x=|a_j|$, $v=|a_l|$,
$r=1/(8C_j H)$ and $\mathcal T=\eta\sum_{x>r}xR_j$.
First work on a trial segment satisfying
\[
          \mathcal D\le 2K H^2,\quad \mathcal T\le 2K H,\quad
          \mathcal B_\xi\le\kappa H^{-2}.                     \tag{3}
\]
We show $\mathcal D\le C_* H^2$ and $\mathcal T\le C_* H$ with $C_*$ independent
of $K$ and of the small constants to be chosen. Choose $K$
larger than $2C_*$. Whenever smallness relative to $K$ is
used below it is imposed **after** this choice.

Important elementary consequences are
\[
 \eta^2\sum q\le(\eta/\xi)\mathcal B_\xi,\quad
 \sum\eta |a_h g_h|\mathbf1_{\{a_h^2\le C e\}}\le C'\mathcal B_\xi,
 \quad |\Delta U_{hi}|\le B^2\eta |a_h| R_h.                 \tag{4}
\]
The second inequality uses Young's inequality with factors
$\sqrt\xi$ and $1/\sqrt\xi$. We will also use $z_{ji}\le C_j H$
with $C_j=B D_0$.

## 2. Only one label can become overwhelmingly larger

There is a small data constant $\tau>0$ such that the following
holds throughout (3). Let $Z_s=\max_{y_i=s} z_{li}$, $s=\pm1$.
If ever $Z_{-s}\le\tau Z$ with $Z_s=Z$, then for the rest of
the segment $Z_s=Z$ and $Z_{-s}\le Z/4$. In particular the
opposite label can never meet the same disparity test.

Reset at the first such pre-step with $Z_s=R$. Choose a
small fixed $\rho>0$ depending only on the grid and minimum
weight. Take a sufficiently large fixed $J$ after $\rho$.
There is a number
\[
                a\in\{1,J^{-1},\ldots,J^{-L^2}\}
\]
with no initial height strictly between $aR/J$ and $aR$,
by disjointness of the open gaps. Take $\tau<J^{-L^2}/(2J)$.
Call heights initially at least $aR$ high, keeping this set
$\mathcal Y$ fixed. They all have label $s$. Work provisionally
up to the first displacement of $u_l$ by $\rho aR/B$,
including the entering step. At every pre-step $Z\le2R$,
$Z_{-s}\le(\tau+\rho a)R$ and each high gate is above
$\alpha R$ where $\alpha=a/2$. We bound the coefficient mass
\[
             \mathcal A=\sum_{k,i\in\mathcal Y}
                                       \eta v_k\beta_{i,k}
\]
on this prefix. All constants carrying a subscript $\alpha$
can be maximized over the finite list of gap choices.

**Small or oppositely signed readout on $l$.** If
$s a_l\le 1/R$, consider a high input with $m_i\le3$. Then
$s g_l\ge c_\alpha R$, for $\rho$ small and $J$ large, since this one residual is bounded
below by a fixed positive constant and opposing heights
are at most $(\tau+\rho a)R$. Moreover $v^2\le C e$ since the high
gate is deep. Thus $v\le C_\alpha(\xi q+e/\xi)/R$.
At a high input with $m_i>3$ we have $x z_{ji}>1$,
since $s a_l z_{li}\le2$. Thus $x>r$ and $j$ is active.
If $s a_l<0$ then $v\alpha R\le v z_{li}<x z_{ji}$.
Otherwise $v\le1/R$. In either case $v\le C_\alpha H x/R$.
The contribution to
$\mathcal A$ from these steps is bounded by
\[
                C_\alpha\mathcal B_\xi/R+C_\alpha H\mathcal T/R .
\]

**Larger, correctly signed readout on $l$.** On steps with
$s a_l>1/R$ the high inputs contribute positively to $a_l g_l$.
By the convex function
$\tfrac12([s a_l]_+^2-R^{-2})_+$, the signed sum
$\sum\eta a_l g_l$ restricted to these steps is at most
$H^2/2$. This includes arbitrary crossings of $1/R$ by
choosing derivative zero at equality. Bound the negative
input terms as follows.

* A shallow term costs at most $\gamma v^2\beta_i$.
* A deep nonlight term implies $v^2\le C e$, and
  $v z_{li}\le 2R^2v^2$ since $v>1/R$.
* At a light wrong gate ($m_i>1$ and $y_i a_l<0$),
  row $j$ is active with $x z_{ji}>1+v z_{li}$. Thus
  $x>r$ and $v z_{li}\le C_j H x$.

Hence the total positive work on these steps is at most
$H^2/2+C(\gamma\mathcal D+R^2\mathcal B_\xi+H\mathcal T)$.
Divide by $\alpha R$ to bound their contribution to
$\mathcal A$.

Combining,
\[
 \mathcal A\le C_\alpha\left(
   R\mathcal B_\xi+(H^2+\gamma\mathcal D+H\mathcal T)/R\right).
\]
By $R>D_1H$, (3), small $\kappa$ and sufficiently large
$D_1$ after $K$, the ratio $\mathcal A/R$ is as small as
desired uniformly over the finite gap choices.

For the [projected displacement lemma](SAME-ROW-RETURNS.md#1-a-projected-estimate-for-perturbed-steps)
use scale $d_*=aR/J$, designate the active inputs outside
$\mathcal Y$, and treat the high terms as errors. Their total
length is at most $B\mathcal A\le d_*$. The designated inputs
have initial heights at most $d_*$. The sum of squared
designated increments is at most $B^2\eta\mathcal D\le d_*^2$.
The sum of their pairings with the old hidden vector on each
prefix is at most $H^2/2+2R\mathcal A\le 2d_*^2$. Indeed the
full pairing telescopes upwards to at most $H^2/2$ by
$u_l\cdot\Delta u_l=\eta a_l g_l$, and the omitted pairings
have absolute sum at most $2R\mathcal A$. All three smallness
requirements here are imposed after choosing $J$.

The lemma bounds the displacement through the endpoint by
$C d_*$ with $C$ depending only on the grid. Take $J>2BC/\rho$
in the preceding choice. This contradicts the proposed exit.
The resulting height bounds imply the stated persistence of
the larger label, after decreasing $\rho$ if necessary.

## 3. The small readout interval of row $j$

Choose $s$ from §2 if the disparity ever occurs in the trial
segment, and either sign otherwise. Then at every pre-step
either $Z_{-s},Z_s\ge\tau Z$ or $Z_s=Z$. Write
$w=s a_j$ and $r=1/(8C_j H)$. On $|w|\le2r$ the contribution
of $j$ to any logit has magnitude at most $1/4$. We claim
\[
 x[-s g_j]_+\le C(\xi q+e/\xi)+\gamma d_j,\qquad
 x^2\mathbf1_{\{\exists i:y_i=-s,\ z_{ji}\ge\gamma x\}}
                       \le C(\xi q+e/\xi).                    \tag{5}
\]
When $s a_l\ge0$, all inputs of label $-s$ have margin at
most $1/4$. If such a deep gate exists, $x^2\le C e$ and (4)
gives both conclusions. Only the negative part of the **net**
oriented gradient is needed in the first inequality.
In its absence all adverse terms are shallow. The same proof
works for either sign when $vZ\le C_0$ for any fixed data
constant $C_0$, since every margin is then bounded above.

Suppose $s a_l<0$ and $vZ>C_0$. In either height case above
$Z_s\ge\tau Z$. Its maximizer is wrong on $l$ with margin
at most $1/4$, so $v^2\le C e$ and the positive contributions
to $s g_l$ are at least $c\tau Z$. Negative contributions are
at most $C/v$, since at label $-s$ the margin is at least
$v z_{li}-1/4$. Take $C_0$ sufficiently large. It follows
that $|g_l|\ge c'\tau Z$ and hence
$\xi q+e/\xi\ge c'' v Z\ge c'' C_0$. This pays both terms
in (5), since $x|g_j|\le x C_jH\le1/4$ and $x^2\le1$.

Let $\psi$ be one on $[0,r]$, decreasing linearly to zero
on $[r,2r]$, and zero above. Use the primitive with derivative
$|w|\psi(|w|)$ and value zero at zero. The derivative has
an absolute Lipschitz bound independent of $r$, and the
primitive has magnitude at most $2r^2$. Use
$|s g_j|=s g_j+2[-s g_j]_+$, Taylor's inequality and (5).
This gives
\[
 \mathcal V:=\eta\sum_{x\le r}|a_j g_j|
       \le C(r^2+\mathcal B_\xi+\gamma\mathcal D_j).           \tag{6}
\]
Here we first sum with the nonnegative cutoff, then restrict
the absolute values to $x\le r$. The summed Taylor error is
at most $C\eta^2\sum q$. Choose $\kappa$ small and $c_\gamma$
sufficiently small after $K$. By (3) the right side is at
most a fixed multiple of $r^2$ and every readout jump has
norm at most $r/100$ by (4).

## 4. Bounding the two linear residual sums

Mark the maximal intervals of pre-steps with $x>r/2$
that reach $x>r$. There are only $O(1)$ such intervals.
Except possibly for the first, the rise to the first
crossing of $r$ costs at least a fixed multiple of $r^2$
in (6) by $|\Delta x|\le\eta |g_j|$, the jump bound and
$x>r/2$ from the first entry onward. On each marked
interval the sign of $a_j$ is fixed. The separator
$(0,-1,1)$ gives
\[
    \sum\eta x R_j\le\sqrt2\|u_{j,\rm end}-u_{j,\rm start}\|
                              \le C H.
\]
These intervals contain every pre-step with $x>r$.
Thus $\mathcal T\le C H$ and the sum of $\eta d_j$ on them
is $O(H^2)$.

On the complementary intervals $x\le r$.
At pre-steps with a deep gate of label $-s$ on $j$,
(5) pays $d_j$ outright. At all others
\[
    x \sum_{y_i=s}\beta_i z_{ji}
               \le |a_j g_j|+\gamma d_j .
\]
Consequently the contribution to $d_j$ at heights at least
$x/2$ is at most $C(\xi q+e/\xi+|a_j g_j|+\gamma d_j)$
in both cases.

For clarity, on any one row $h$ and any interval, the
[small-height displacement argument](POLYNOMIAL-CAP-DRIFT.md#1-displacement-from-small-active-heights)
with height cutoff $|a_h|/2$ yields
\[
 \mathcal D_h\le C\left(\max a_h^2+\eta\sum |a_hg_h|
                +\eta\sum a_h^2\sum_{z_{hi}\ge|a_h|/2}
                                         \beta_i\right).     \tag{7}
\]
Indeed on each same-sign band of magnitudes $[m/2,2m]$
starting at $m$ use gates below the cutoff as small
functionals, bounded at both step endpoints by $C m$ when
active. The remaining terms cost their total increment
length. Multiply the resulting displacement bound by
$2\sqrt2 m$ and use the separator. Completed bands pay their
starting squares by $4\eta\sum |a_hg_h|$, while one last
band costs at most the maximum square.

Apply (7) on the bounded number of complementary intervals.
By (6) and the preceding estimate their total contribution
is at most $C(r^2+\mathcal B_\xi+\gamma\mathcal D_j)$.
Absorbing gives $\mathcal D_j\le C H^2$.

For $l$, on marked steps use $v^2\le C e$ and (4).
On the remaining steps the **negative input work** on $l$
is at most
\[
             \gamma d_l+C_j H x R_j\mathbf1_{\{x>r\}} .
\]
This follows by the shallow bound and the light wrong-gate
comparison in §2. Thus the negative part of $a_lg_l$ is paid
on all steps. Its signed time sum with factor $\eta$ is at
most $H^2/2$. This gives
\[
       \eta\sum |a_lg_l|\le
       C(H^2+\mathcal B_\xi+\gamma\mathcal D_l+H\mathcal T).
\]
On an unmarked step the contribution to $d_l$ at heights
at least $v/2$ costs at most twice the absolute input work,
which is bounded by $|a_lg_l|$ plus twice the negative input
work. On marked steps pay directly by $C e$. Applying (7)
and absorbing $C\gamma\mathcal D_l$ gives
$\mathcal D_l\le C H^2$. This completes the trial bound.

## 5. Removing the trial budgets

The constant $C_*$ in §1 depends only on the data and $D_0$.
The small-height displacement constants are fixed by the grid.
Fix $\rho,J,\tau$ in §2 first. Choose the comparison threshold
$C_0$ of §3 using $\tau$. Choose $K>2 C_*$, then $D_1$ large,
$\kappa,c_\gamma$ small, and finally $c$ small enough for
the step bounds. The small constants enter §4 only through
the requirements $\mathcal B_\xi,\gamma\mathcal D\le r^2$
and the jump and absorption inequalities. The choice of
$D_1$ may be increased without changing $C_*$.

On any segment with just the bound on $\mathcal B_\xi$ in (3),
a first passage of $\mathcal D$ above $K H^2$ or of
$\mathcal T$ above $K H$ cannot occur. The two entering
increments are at most $\eta H^2,\eta H$ respectively,
so the prefix through it meets (3) and the trial bound
contradicts the passage. Finally take maximal consecutive
prefixes with $\mathcal B_\xi\le\kappa H^{-2}$ and append
the first violating step separately, restarting just after
that step. The prefix may be empty. Each such piece costs
at most $K H^2+\eta H^2$ in $\mathcal D$, and all but
the possible last piece pay $\kappa H^{-2}$ in
$\mathcal B_\xi$. This proves (2).

## 6. Reproduction

Run `python -B verify_o8_label_disparity.py`. The finite
checks test the height gap, truncated primitives, orientation
alternatives, and budget scalings. The trial and uniform
bounds are analytic. This estimate alone does not decide the
strict probe verdict or the selection probability.

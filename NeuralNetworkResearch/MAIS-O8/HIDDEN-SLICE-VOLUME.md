# O8 — a hidden-coordinate volume estimate for interacting mask words

Take any fixed number $s\ge1$ of surviving units and a bounded
set of balanced endpoints with zero readouts. Use the original
simultaneous logistic update and a finite set of permitted masks.
For each unit choose an orientation of the readout, absorbing that
sign into the corresponding gradient column. In readout and hidden
difference coordinates $(a,v)\in\mathbb R^s\times\mathbb R^{3s}$
the derivative of the analytic extension of a mask step at an
endpoint has the form $I+\eta L_K$ where
\[
             L_K=\begin{pmatrix}-C&K^\top\\ K&0\end{pmatrix}.
\]
Here $C$ is the nonnegative semidefinite weighted Gram matrix of
the oriented limiting activations divided by four. Its norm is
bounded on the endpoint set. All permitted masks agree on the
strict gates. The $j$-th column of $K$ places the oriented masked
half-gradient $k_j$ in the $j$-th hidden block, zero elsewhere.
These formulas follow by differentiating the update at zero
readouts, including at limit ties by using one branch at a time.

Assume fixed nonzero vectors $w_j$ such that for every permitted
mask
\[
         k_j=w_j+e_j,\quad e_j\perp w_j,\qquad
         \|e_j\|\le\rho\|w_j\|,\qquad \rho<2 .              \tag{1}
\]
The $e_j$ can vary with the mask. All constants below may depend
on the fixed vectors, the indicated strict gap, the width and the
bound on $C$. A fixed-mask unit can take $w_j=k_j$.

**Lemma.** For all sufficiently small steps there is a constant
$D$ independent of the step such that the following holds locally
at every such endpoint. Restrict to a ball in which the entire
trajectory segment remains, to any one specified word of $n$
permitted masks and to any fixed initial readouts. On this set
the map from initial to final hidden coordinates is injective,
with inverse Lipschitz constant at most
\[
                     2(1-D\eta^2)^{-n/2}.                  \tag{2}
\]
The ball may shrink with $\eta$ and the endpoint. In particular
the volume cost of pulling back a set in the hidden coordinates
on this slice is at most $2^{3s}(1-D\eta^2)^{-3sn/2}$. This
order is useful when the readout Gram matrix has large norm or
a kernel. The estimate does not charge a factor exponential in
$\eta n\,\operatorname{tr} C$.

## Proof

Let $W$ be the hidden-column matrix with entries $w_j/\|w_j\|^2$
in their own blocks. Then $W^\top K=I$ and
\[
 (K^\top v)\cdot(W^\top v)
 =\sum_j\frac{(w_j\cdot v_j)^2+(e_j\cdot v_j)(w_j\cdot v_j)}
                   {\|w_j\|^2}
 \ge-\rho^2\|v\|^2/4 .                                    \tag{3}
\]
For a constant $A>0$ consider
\[
                 I_*(a,v)=\|v\|^2-\|a\|^2+
                                    A\eta a\cdot W^\top v .
\]
Completing the square in $a$ gives $I_*\le(1+O_A(\eta^2))\|v\|^2$.
Write $B$ for a common upper bound on $\|K\|$.
Under the linear update the increment is
\[
 \begin{split}
 \Delta I_*={}&2\eta a^\top C a+
       \eta^2(\|K a\|^2-\|K^\top v-Ca\|^2)\\
 &+A\eta^2(\|a\|^2+(K^\top v-Ca)\cdot W^\top v)
       +O_A(\eta^3)(\|a\|^2+\|v\|^2).
 \end{split}
\]
The $2\eta^2\|Ca\|^2$ loss is absorbed by $\eta a^\top C a$
for small $\eta$, using $C^2\preceq\|C\| C$. The term
$A\eta^2|(Ca)\cdot W^\top v|$ is absorbed by the other
$\eta a^\top C a$ and $O_A(\eta^3)\|v\|^2$ by Young's inequality.
Using (3) gives
\[
 \Delta I_*\ge \eta^2[A\|a\|^2-(2B^2+A\rho^2/4)\|v\|^2]
                 -O_A(\eta^3)(\|a\|^2+\|v\|^2).
\]
Choose $A$ large enough and $D$ strictly between
$2B^2+A\rho^2/4$ and $A$. Then
$\Delta I_*+D\eta^2 I_*$ dominates a strictly positive constant
times $\eta^2(\|a\|^2+\|v\|^2)$ for sufficiently small steps.
A perturbation of the linear update by any matrix of norm at
most $\eta^3$ preserves the weak inequality. Take one ball where
every permitted analytic extension has derivative this close to
its value at the center. The mean difference operator along a
segment inside the ball obeys the same bound. The segment need
only be evaluated by the specified extension, since its endpoints
use the same mask on this step.

On a fixed word and initial-readout slice the initial difference
has $I_*=\|v\|^2$. Iteration yields (2) by the upper bound on
$I_*$ in terms of the final hidden difference. The inverse
Lipschitz bound implies the claimed volume comparison for outer
measure by the defining covering inequality for Hausdorff measure.

## Use with a moving endpoint

Suppose on a localized tail the hidden variables at time $n$ are
within $O(d^n)$ of a fixed codimension-$p$ linear subspace, with
$d<1$. The endpoints can vary within this subspace. In a bounded
ball the terminal hidden volume is $O(d^{pn})$. For $N_n$ possible
mask words, the initial hidden volume on each fixed-readout slice
is at most
\[
                 O\big(N_n d^{pn}(1-D\eta^2)^{-3sn/2}\big).
\]
If this tends to zero, Fubini and finite-time absolute continuity
give nullity. Countable localization can specify rational balls
inside the neighborhoods above, rational decay bounds, integer
tail starts, integer tube constants and word lists from a fixed
countable family of sequences of lists. The list for each length
must cover every path in the same localized set. When using
a common analytic reference derivative for a ball, it suffices
that the difference estimate holds throughout that ball. No
conditioning on an individual endpoint is needed.

Run `python -B verify_o8_hidden_slice.py` with SymPy. The replay
checks positive definiteness of the exact one-step defect in 80
two-unit examples, including singular Gram matrices, and the
corresponding pencil identities. These finite checks illustrate
the inequalities. The inverse estimate uses the argument above.

# O8 — an expanding readout direction that can change with time

Use [the simultaneous update](SECANT-EXPANSION.md) at positive
diversity, fixed $L\ge4$, any fixed finite width and any
fixed $\eta>0$. The initial law is absolutely continuous.
Use $Z,P,A,f$ from [the scale theorem](DIVERGENT-SCALE-LOGITS.md).
Singular values are in decreasing order, padded by zeros.

**Theorem 3.** For every width the following event is null:
\[
 P\to\infty,\qquad A=o(P),\qquad \sup_n\|f_n\|<\infty,\qquad
                         s_2(Z)=o(P).                        \tag{1}
\]
No convergence or fixed lower bound on either individual
row's normalized height is required. The leading direction
may turn without a limit.

**Corollary.** At width two, almost surely
\[
           P_n\to\infty\quad\Longrightarrow\quad
                           \limsup_n P_n\|a_n\|=\infty .       \tag{2}
\]
Indeed if the product remains bounded, the logits are
bounded, $A=o(P)$, and [the full rank estimate](FULL-RANK-PASSAGES.md)
gives $s_2(Z)=o(P)$. Width one follows directly.
The implication also holds with at most two surviving
rows after any finite time, using $A$ of the survivors.
Frozen rows no longer affect training, and absolute
continuity at a finite time passes to a marginal.

## 1. A cone at the first of two states

Localize the raw logit bound by a positive integer $C$.
Consider pre-step states satisfying
\[
       \|f\|\le C,\qquad P\ge P_0,\qquad
                 A\le\delta P,\qquad s_2(Z)\le\delta P        \tag{3}
\]
for small $\delta>0$ and large $P_0$ to be fixed. Write
$r$ for a unit leading right singular vector of $Z$.
The line is unique because $s_1(Z)\ge P$.
Use $e=(r,0)$ with coordinates ordered as readouts,
then hidden parameters. For two states $\theta^0,\theta^1$
put $\Delta=\theta^1-\theta^0$ and take the line at
**state zero**. Our cone is
\[
                        |e^\top\Delta|\ge\|\Delta\|/2 .        \tag{4}
\]

Suppose both states satisfy (3), obey the same training
mask, and (4) holds. Put $S=P(\theta^0)$.
Then $\|\Delta\|\le2(A^0+A^1)$ and
$P^1\le S+B\|\Delta\|$. Thus $\|\Delta\|\le8\delta S$
for sufficiently small $\delta$. This controls the entire
activation difference by $O(\delta S)$, even without a
bound on either hidden norm.

Use the [exact secant formula (5)](SECANT-EXPANSION.md#the-full-update-difference),
valid at every width by the separate row blocks:
\[
       \Delta'=(I-\eta M+\eta J)\Delta,\qquad
       M=\sum_i\kappa_i q_i q_i^\top,\qquad \|J\|\le B .
\]
Here $q_i$ is the gradient of the bilinear signed margin
at the midpoint in the common mask. Each divided difference
$\kappa_i$ is bounded above by $\omega_i$ and below by
$c_C\omega_i>0$ since both endpoint logits are bounded.
Let $d=Z^0 r$. The rank-one approximation $d r^\top$
has residual operator norm at most $\delta S$.
The readout part of $q_i$ is the signed mean activation
row at input $i$, while its hidden part has norm
at most $B(A^0+A^1)/2$. Therefore
\[
 \|q_i-y_i d_i e\|\le C_1\delta S,\qquad
 M=\alpha ee^\top+E,\quad
 \alpha=\sum_i\kappa_i d_i^2\ge c_* S^2,\qquad
 \|E\|\le C_2\delta S^2 .                                    \tag{5}
\]
Use $\|d\|=s_1(Z^0)\ge S$ and the positive minimum
weight. All constants may depend on the fixed data,
width, step and logit bound, but not on the particular
line or state.

Choose $\delta$ small and $P_0$ large so
$1+\eta B+\eta C_2\delta S^2\le\eta c_* S^2/16$.
Then $\Delta'$ differs from
$-\eta\alpha e(e^\top\Delta)$ by at most one eighth of
the norm of that vector. In particular
\[
                     \|\Delta'\|\ge
                    (\eta c_* S^2/4)\|\Delta\| .              \tag{6}
\]
For $\Delta\ne0$ its new direction has absolute
projection at least $7/9$ on the old line.

## 2. Transport to the next line

The activation matrix of the first trajectory changes
by at most $C_3 A^0\le C_3\delta S$ in operator norm.
This uses Lipschitz continuity alone, so the next mask
can be different. In particular the next leading
singular value is at least $S/2$ and the second at most
$(1+C_3)\delta S$. For a unit leading left singular
vector $l'$ the new right direction is
$(Z^{0\prime})^\top l'/s_1(Z^{0\prime})$. Its projection
orthogonal to $r$ has norm at most $2(1+C_3)\delta$ by
the same rank-one approximation. Decrease $\delta$
so the next unit vector $e'$ is within $1/8$ of $e$
up to sign. This gives (4) at the next step. All cone
directions used by this pair belong to the first
trajectory. No comparison of successive directions
on different trajectories is required.

## 3. A null tail

Increase $P_0$ until the factor
$\lambda=\eta c_* P_0^2/4$ in (6) exceeds
$2^{m L^2}(1+\eta B)$. Choose a finite set of unit
readout directions so that every leading line has
absolute projection at least $1/2$ on one of them,
and partition initial states satisfying (3) by the
first such choice. This partition is Borel by simplicity
of the leading singular value.

In an initial ball of radius $R$, fix a part and a line
parallel to its chosen readout direction, holding all
orthogonal coordinates fixed. Two states on this line
start in the cone of state zero. If both stay in (3)
for $n$ pre-steps with the same word of masks, (6) and
§2 imply initial distance at most
\[
                    2R((1+\eta B)/\lambda)^n
\]
since $\|\theta'\|\le(1+\eta B)\|\theta\|$. There are
at most $2^{m L^2 n}$ mask words. The resulting length
bound tends to zero. Fubini on each of the finitely
many parts, then countable unions over balls, finite
reset times and logit bounds as in
[the fixed direction proof](SECANT-EXPANSION.md#3-a-finite-mask-word-and-the-null-event)
give nullity. The constants in (3) are fixed for each
$C$, so (1) is included.

These results leave open repeated returns from large
activation, unbounded products (including mutual
cancellation), and the general positive-diversity
probe probability. They do not infer convergence of a
strict sign from convergence of training logits.

## 4. Finite checks

Run `python -B verify_o8_moving_direction.py` with mpmath.
At 100-digit precision it tests cone transport and expansion
on 36 pairs with widths two through four, plus 48 comparisons
of the concavity and Taylor inequalities along full-rank
blocks. It does not certify a limiting window, a uniform
threshold or a null event by simulation.

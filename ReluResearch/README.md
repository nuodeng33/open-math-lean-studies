# Two-hidden-layer integer ReLU networks for MAX7

Research note, 29 November 2026. Let $M(x)=\max_{0\le i<7}x_i$ for real
seven-vectors. Cheng's preprint reports that the least positive integer
multiplier achievable by a two-hidden-layer integer-parameter ReLU network
belongs to $\{2,6\}$. The unrestricted choice between the two values remains
open in the sources reviewed. This project proves a restricted architecture
obstruction and an interpolation result. The historical priority of the two
results is unverified. [Cheng, Theorem 1 and Sections 7–8](https://arxiv.org/html/2611.27018v1).

## A 79-point obstruction

Write $r_+=\max(0,r)$. Pick distinct coordinates $a,b$, and any subset
$S$ of the other five. The family consists of all gates

$$
h_{a,b,S}(x)=\left((x_b-x_a)_+-\sum_{j\in S}(x_j-x_a)_+\right)_+ .
$$

Every gate has two hidden ReLU layers. Each gate may choose its own indices.
There are 1,344 labeled choices before identifying redundant functions.
Add arbitrary integer output combinations, a constant and linear terms.
**No nonzero integer multiple of MAX7 belongs to this span**, even when
equality is required only on the integer lattice.

Here is the signed certificate, with $e_i$ a coordinate vector, $\mathbf1$
the all-ones vector, and sums over ordered pairs.

$$
\begin{aligned}
D(f)={}&2\sum_{i\ne j}f(e_i-e_j)-\sum_{i\ne j}f(-e_i-e_j)\\
 &-4\sum_i f(-e_i)-10\sum_i f(e_i)-6f(\mathbf1)+62f(0).
\end{aligned}
$$

The functional is invariant under all permutations. It annihilates the
constant, the coordinates, and one gate for each of the six values of
$|S|$, whereas $D(M)=8$. These integer identities also give separation
for real output coefficients by linearity. The formal theorem uses integer
coefficients, as required by the research question. Giving a *single*
competitor weight two already leaves this span. The resulting gate has
pairing $-2$, so this certificate cannot exclude general integer networks.
Cheng's finite-dictionary obstruction uses a different dictionary and a
different character. An inclusion between the two spans has not been
established. [Related finite-dictionary work](https://arxiv.org/html/2611.27018v1#S7).

The priority network in the Lean source interpolates all 128 Boolean inputs
inside the restricted dictionary. It adds to $x_0$ the successive positive
remainders of $(x_i-x_0)_+$ after subtracting the preceding positive margins.
On Boolean inputs only the first positive margin survives.

## An explicit positive interpolation result

**For every finite collection of arbitrary real seven-vectors, there is one bias-free
two-hidden-layer network with integer weights which agrees with MAX7 on all
nonnegative real rays through those vectors.** In particular, no finite
set of real input evaluations can distinguish MAX7 from all integer-weight
networks of unrestricted width at this depth.

For an integer bound $K\ge0$, the first layer computes positive coordinate
differences. At each coordinate let

$$
q_i(x)=\sum_j(x_j-x_i)_+ .
$$

For integer inputs with $M(x)-x_0\le K$, a nonmaximal coordinate has
$q_i\ge1$ and a maximal coordinate has $q_i=0$. For each candidate $i$
and each subset $T$ of indices earlier in the order, form one second-layer
gate

$$
\left(x_i-x_0-K\left(q_i+\sum_{j\in T}q_j\right)\right)_+ .
$$

Add these gates with signs $(-1)^{|T|}$, and add $x_0$. A gate with a
positive penalty contributes zero. For the first maximizing coordinate
exactly the empty subset has zero penalty. For every later maximizer the
subsets cancel in pairs by toggling an earlier maximizer. The linear
signals use signed ReLU pairs within the stated depth. For a finite sample of
arbitrary real vectors, take an integer $K$ at least
$(M(x)-x_0)/q_i(x)$ for every sample and every strictly positive deficit.
Then any nonzero penalty sum in a gate suppresses its output. Positive
homogeneity gives the ray conclusion. The network depends on $K$. The existence of one
integer network for all real inputs remains open for multiplier two.

## Reproduction

The project pins Lean 4.24.0 and mathlib. With elan and Git available, run
from this directory:

~~~sh
lake exe cache get Mathlib.Data.Real.Basic Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Tactic.Ring Mathlib.Data.Real.Archimedean Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Tactic.Linarith
lake build
python anchor_search.py
~~~

The Python script has no external dependencies. It checks all 1,344 labeled
features and independently searches orbit evaluations over two and three
input levels. The Lean project checks the 79-point certificate, transfer to
real inputs, gate-depth membership, and the interpolation statements using
the kernel. Its principal results are Max7.RealModel.anchors_not_max_multiple,
Max7.Bounded.network_correct, and Max7.RealSamples.interpolate_real_rays.
The build prints their axiom dependencies. Max7.heavy_not_in_span checks
the example involving a competitor of weight two.

The Python experiment and the Lean formalization were produced with OpenAI
Codex assistance. This note has not undergone independent peer review.

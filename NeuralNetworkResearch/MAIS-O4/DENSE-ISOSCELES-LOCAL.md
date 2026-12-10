# A suboptimal isosceles branch at the dense end

For three features in two hidden dimensions at $S=0$, there is a strict isosceles local minimum after fixing rotation, with coherence in $(0.60003,0.60004)$. Its loss exceeds that of the [dense equilateral model](DENSE-FIRST-CAP.md) by an amount in $(0.000003,0.00000301)$. It continues to a strict local minimum for sufficiently small positive $S$ and is feasible for every cap $c\ge0.601$ in that interval. It remains suboptimal by direct comparison with the feasible equilateral model. This separates a competing local branch from any global dense continuation.

## Rational coordinate model

Fix the first column to be $(r,0)$ and write the other two as $(-s,t)$ and $(-u,-v)$ with all five displayed parameters positive. The squared lengths are $r^2,s^2+t^2,u^2+v^2$. Near the candidate the three off-diagonal Gram entries are negative, with magnitudes $rs,ru,tv-su$. Write $e_i$ for the affine preactivation mean minus $1/2$ in row $i$. These offsets are independent bias coordinates.

For a row with squared length $a$ and off magnitudes $g,h$, reflect the two off-target uniforms separately as needed. The deepest negative intercept at own input zero is then
$$
D=(g+h-1+a)/2-e .
$$
In the chamber $0<D<\min(a,g,h)$, the expected gain from clipping on this row is $(a+1)D^5/(60a^2gh)$. To obtain this, integrate the difference between clipped and unclipped own-input losses at a fixed negative intercept, giving $(a+1)/(3a^2)$ times the cube of its negative part. The remaining integral over the two off-input coordinates is $D^5/(20gh)$. Therefore the total dense loss in this chamber is
$$
\frac{\operatorname{tr}((I-G)^2)}{12}
 +\sum_i e_i^2
 -\sum_i \frac{(a_i+1)D_i^5}{60a_i^2 g_i h_i}.
$$

## Isolation and local minimality

Restrict first to the reflection-fixed set $s=u$, $t=v$, $e_1=e_2$. The [rational verifier](verify_dense_isosceles.py) isolates the five-variable stationary root in a radius-$10^{-12}$ box about
$$
(r,s,t,e_0,e_1)
\simeq
(0.660044310874,0.534786942551,0.712984642530,
 -0.000063832289,-0.001833162167).
$$
Its loss is approximately $0.083092593889$. The reflection interchanges the last two columns and reflects the ambient second coordinate. By loss invariance, the odd-direction derivatives vanish at a fixed tuple. Stationarity on the fixed set therefore implies stationarity in the full eight-variable coordinate chart.

The verifier checks the clipping chamber, the full positive definite Hessian, and the loss and coherence bounds with outward rational intervals. It also checks that no conditional vertex lies on a hinge. Thus the exact support-weighted loss is analytic near the root when $S$ varies. The implicit function theorem and positive Hessian continue the strict local minimum to small positive sparsity. The strict gap from the equilateral value also persists by continuity. The comparison locates the branch relative to the equilateral trial, leaving the global minimum over other possible dense configurations to be established.

Run `python -B NeuralNetworkResearch/MAIS-O4/verify_dense_isosceles.py` from the repository root. The value comparison uses the exact equilateral enclosure checked in `verify_dense_first_cap.py`.

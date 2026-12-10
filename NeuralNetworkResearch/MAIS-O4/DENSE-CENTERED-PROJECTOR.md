# Exact dense loss for mean-matched orthogonal projectors

For three independent uniform inputs and a planar tied ReLU model, restrict the Gram matrix to a rank-two orthogonal projector and take the biases so the mean preactivation in each row is $1/2$. The minimum loss in that family is
$$
\frac{1}{12}-\frac{1}{4608}=\frac{383}{4608},
$$
attained at the equilateral projector. The [optimized equilateral row gain](DENSE-FIRST-CAP.md#3-a-sharp-row-gain-bound-and-the-dense-optimum) gives a strictly lower loss $1-3A$ in the full model, so every dense global optimizer lies outside the mean-matched projector family. This exclusion persists at sufficiently small positive sparsity with the matching mean $q/2$ by compactness of the projector family and uniform continuity of its loss.

Write the Gram matrix as $I-zz^\top$ with $\|z\|=1$. At $S=0$, each off-target uniform can be reflected separately at fixed mean preactivation. Thus the loss in the projector family depends only on the magnitudes of the null coefficients. By relabeling and removing their common scale, use $(1,x,y)$ with $0\le y\le x\le1$. For a row whose unnormalized null coordinate is $t$ and whose partners have coordinates $u,v$, put $d=t^2+u^2+v^2$. The squared length is $a=1-t^2/d$ and the off magnitudes are $g=tu/d$, $h=tv/d$. The smallest preactivation after reflection is $-b$, where
$$
b=\frac{t(u+v-t)}{2d}.
$$
The unrectified loss is $1/12$ because the residual is a rank-one projection of the centered input. If $b>0$, then $b<a$, since $t(u+v-t)\le(u+v)^2/4\le(u^2+v^2)/2$. Thus clipping saves $(a+1)/(3a^2)$ times the mean of $(b-gY-hZ)_+^3$ over the two off-target uniforms. Iterating the integral, the row saving equals
$$
\frac{a+1}{60a^2gh}\left[b_+^5-(b-g)_+^5-(b-h)_+^5+(b-g-h)_+^5\right].
$$
If $x+y\ge1$, the three null magnitudes satisfy the triangle inequalities. Each $b\ge0$ and neither $b-g$ nor $b-h$ is positive. If $x+y\le1$, the row with null coordinate $1$ never clips. In each other row label the partner of null magnitude $1$ first. Then only $b$ and $b-h$ can be positive. Cases with vanishing coefficients follow by continuity of the original model.

In each region the [verifier](verify_dense_centered_projector.py) clears positive denominators in $1/4608$ minus the sum of the three savings. It parameterizes the region by a unit square and checks every Bernstein coefficient of the resulting numerator is nonnegative with exact rational arithmetic. It evaluates the equilateral projector with the exact support loss to verify equality.

Run `python -B NeuralNetworkResearch/MAIS-O4/verify_dense_centered_projector.py`.

# The finite-sparsity three-feature switch near the scaled transition

Let \(q=1-S\), \(m=3\), \(n=2\), \(h(d)=(2d^2-d^3)/3\), and \(t(c)=\sqrt{(1-c)/2}\). Put
\[
H(c)=h(c)+2h(t(c)).
\]
The limiting transition \(c_0\simeq0.60997578\) solves \(H(c_0)=3/8\) on the strictly descending branch. For all sufficiently small positive \(q\), on a fixed neighborhood of \(c_0\) the exact O4 frontier is the minimum of two specified analytic risk branches. Their values cross once, at a cap \(c(q)\) analytic in \(q\) near zero, with
\[
c(q)=c_0+\gamma q+O(q^2),\qquad \gamma\simeq-0.14552628.
\]
At \(c(q)\) the equilateral and cap-saturating isosceles configurations are both global minimizers, with no other geometry. The frontier is continuous with a strictly negative right derivative and zero left derivative there.

## Identification of the two competing branches

Let \(L_{\mathrm{lo}}(q)\) be the exact equilateral value from the [first-cap calculation](EXACT-FIRST-CAP.md). The [local strong convexity proof](EXACT-SIMPLEX-PLATEAU.md) identifies that same equilateral parameter tuple whenever an optimizer is close to the low leading frame, because its proof of local strong convexity and unconstrained stationarity does not require a cap margin. The equilateral tuple is feasible throughout a fixed closed neighborhood \(I\) of \(c_0\) inside \((1/2,1)\).

Let \(L_{\mathrm{hi}}(q,c)\) be the [isosceles value](EXACT-HIGH-CAP-ISOSCELES.md#4-uniform-high-branch-localization-near-the-transition) with negative normalized Gram magnitudes \((c,t(c),t(c))\). The boundary optimum, its positive bias branch, and its joint analyticity hold uniformly in a sufficiently small \(I\). The isosceles tuple is feasible throughout \(I\), even when its value is larger than the equilateral value. Any global optimizer close to the high leading frame must lie on the isosceles branch.

For small positive \(q\), these two neighborhoods contain every global minimizer at caps in \(I\). Otherwise a sequence with \(q\to0\) and varying caps would have a limit, after relabeling and normalization, attaining the scaled envelope at some cap in \(I\), without being either of its two possible frames. This contradicts the [uniform limiting classification](THREE-FEATURE-HIGH-SPARSITY.md). The length and bias localization in the two exact branch proofs therefore applies. Because both branches are feasible and at least one contains a global minimizer,
\[
 P_{3,2,1-q}(c)=\min\{L_{\mathrm{lo}}(q),L_{\mathrm{hi}}(q,c)\}\qquad(c\in I).
\]

The difference divided by \(q^2\) has an analytic extension across \(q=0\), with value \(H(c)-3/8\) there. Indeed, both analytic risks have zero constant and first \(q\)-coefficients throughout \(I\). At \(c_0\) the \(c\)-derivative of the extended difference is \(H'(c_0)<0\). The implicit function theorem gives a unique \(c(q)\) near \(c_0\). Shrink \(I\) and the \(q\)-range so that the derivative stays negative and this is the only crossing on \(I\). The exact minimum representation then gives both the optimizer classification and the stated one-sided derivatives at the switch.

## First displacement of the finite-sparsity switch

For a fixed obtuse unit frame, put \(d_{ij}=-\langle W_i,W_j\rangle\). The bias on either analytic branch is \(O(q^2)\). The length response \(a_i=1+\alpha_i q+O(q^2)\) minimizes the cubic contribution
\[
\sum_i\left(\frac{\alpha_i^2}{3}+\alpha_i\sum_{j\ne i}A_1(d_{ij})\right),
\qquad A_1(d)=-d/2+2d^2/3-d^3/4.
\]
The squared term is from the own-only events; the linear term uses the two-active loss derivative in the length, including the induced change of the cross entry, as computed in the isosceles proof. The cubic value of these terms is \(-\tfrac34\sum_i(\sum_{j\ne i}A_1(d_{ij}))^2\). The two-active probability \(q^2(1-q)\) contributes the negative of the leading scaled loss at cubic order. Terms from the small biases are of higher order for this value calculation.

The remaining cubic contribution is the loss when all three inputs are uniform at unit lengths and zero biases. For a single row with negative entries of magnitudes \(h,k\), put \(V=hY+kZ\) with independent uniform \(Y,Z\). The row loss averaged over its own uniform input is \(V^2-\tfrac23 V^3\) for \(V\le1\), and \(1/3\) for \(V\ge1\). For \(h,k\in(0,1)\), this gives the explicit integral
\[
B(h,k)=\frac{h^2+k^2}{3}+\frac{hk}{2}
-\frac{h^3+k^3}{6}-\frac{h^2k+hk^2}{3}
+\frac{(h+k-1)_+^4}{12hk}
+\frac{(h+k-1)_+^5}{30hk}.
\]
The last two terms integrate \((V-1)^2+\tfrac23(V-1)^3\) on the upper triangle \(V>1\).

With \(w=1-2t^2\), the high-branch cubic coefficient near the switch is therefore
\[
G(t)=2B(w,t)+B(t,t)-h(w)-2h(t)
-\frac34\left[2\bigl(A_1(w)+A_1(t)\bigr)^2+\bigl(2A_1(t)\bigr)^2\right].
\]
In this region \(w+t>1\) and \(2t<1\), so the formula is rational in \(t\). The same computation for three equal magnitudes \(1/2\) gives \(7/1024\), agreeing with the first-cap expansion. Substitution in the analytic equality gives
\[
\gamma=c'(0)=\frac{7/1024-G(t_0)}{H'(c_0)},\qquad
t_0=\sqrt{(1-c_0)/2}.
\]
The [exact arithmetic check](verify_sparse_frontier.py) isolates \(t_0\) by its quartic and certifies \(-146/1000<\gamma<-145/1000\) using rational polynomial root counts. The sign is not inferred from a floating-point estimate.

## Uniform exact interval below any fixed cap less than one

Fix \(c_{\max}\in(c_0,1)\). For all sufficiently small \(q>0\), one set of formulas holds simultaneously for \(0\le c\le c_{\max}\):
\[
P_{3,2,1-q}(c)=
\begin{cases}
v,&0\le c<1/2,\\
L_{\mathrm{lo}}(q),&1/2\le c\le c(q),\\
L_{\mathrm{hi}}(q,c),&c(q)\le c\le c_{\max},
\end{cases}
\qquad v=q/3-q^2/4.
\]
The two formulas at \(c(q)\) agree. For caps below \(1/2\) the planar packing bound permits at most two columns. For the rest, use the exact low plateau below a compact subinterval of the switch neighborhood and the exact minimum representation in that neighborhood. Above this neighborhood, the isosceles branch proof is uniform on every compact subinterval of \((c_0,1)\). In detail, the high scaled minimizer is unique up to relabeling, the slope forcing cap saturation and the free-angle curvature have strict signs, and the two lower-tail chambers have strict margins. These bounds persist uniformly on the compact subinterval. The stationary system has the same invertible Jacobian at \(q=0\) for each such cap, so finitely many implicit-function neighborhoods give one sufficiently small \(q\)-range. Their solution branches agree on overlaps by local uniqueness. The high leading optimizer localization is uniform by taking subsequences with varying caps. This covers the remaining caps up to \(c_{\max}\).

For five features in two dimensions, below \(c_4=\cos(\pi/4)\) the planar packing bound permits at most three nonzero columns. Deleting or appending zero columns at their mean gives \(P_{5,2,1-q}(c)=2v+P_{3,2,1-q}(c)\) for \(0\le c<c_4\). Taking \(c_{\max}=c_4\) in the formula above therefore determines the five-feature frontier on the entire half-open interval \([0,c_4)\) for sufficiently small \(q\). It also determines the left limit at \(c_4\). This does not give the value at \(c_4\) itself, where four columns first become feasible, or a formula for general sparsity.

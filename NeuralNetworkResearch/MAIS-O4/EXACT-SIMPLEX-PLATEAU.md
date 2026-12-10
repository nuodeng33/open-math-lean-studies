# The exact high-sparsity simplex plateau in the three-feature O4 frontier

Fix \(\varepsilon>0\) with \(1/2<c_0-\varepsilon\), where \(c_0\simeq 0.60997578\) is the [scaled transition cap](THREE-FEATURE-HIGH-SPARSITY.md). For \(m=3,n=2\) and all sufficiently small positive \(q=1-S\) (depending on \(\varepsilon\)),
\[
P_{3,2,1-q}(c)=P_{3,2,1-q}(1/2) \qquad (1/2\le c\le c_0-\varepsilon).
\]
Every global optimizer in this interval is the common-length, common-bias equilateral triangle of the [exact first-cap theorem](EXACT-FIRST-CAP.md), up to permutations and orthogonal transformations. In particular the plateau value here is an exact stationary branch at fixed positive sparsity.

## Localization in a common convex box

The unit simplex is feasible throughout the cap interval and has total loss \(O(q^2)\), uniformly. The uniform high-sparsity classification localizes all global minimizers to unit, all-obtuse equilateral triangles with biases tending to zero as \(q\downarrow0\). Choose a cyclic ordering of the oriented directions and use their angle gaps \(\theta=(\theta_1,\theta_2,\theta_3)\) near \(2\pi/3\), with \(\sum\theta_i=2\pi\). This describes the whole small neighborhood modulo rotations and permutations. In addition to the angles, use \(a_i=\|W_i\|^2\) and the biases \(b_i\). The risk on that neighborhood can be considered without imposing the cap.

On the event when only feature \(i\) is active, the own-row loss is \(q(1-q)^2\phi_{a_i}(b_i)\), with \(\phi\) as in the first-cap theorem. The Hessian of this own-row risk before the probability factor is positive definite near \((1,0)\), and its value and gradient vanish at \((1,0)\). The uniform total loss bound therefore gives \(|a_i-1|+|b_i|\le C\sqrt q\). For a fixed sufficiently large \(C\), all constrained optimizers and the first-cap branch are in a convex box with these length and bias bounds and a small fixed angle neighborhood of the regular triangle in the hyperplane \(\sum\theta_i=2\pi\). Enlarge \(C\) slightly if needed to place them in the interior of the length and bias bounds.

## Strong convexity on the local box

Write \(h_{ij}=-g_{ij}>0\) for the negative Gram entries in the box. These are smooth in the lengths and angles and uniformly bounded away from zero; their derivatives through second order are bounded. The box can be chosen so that every \(h_{ij}\) is strictly smaller than the own squared length on either of its rows, by a fixed margin. Split the risk by the support of the uniform inputs.

1. **No uniform inputs.** This part is a convex multiple of \(\sum_i(b_i)_+^2\).
2. **One uniform input, on the row itself.** The sum of these terms has a Hessian in the length and bias variables bounded below by \(\gamma q I\) for \(q\) small with \(\gamma>0\), and it has no angular derivatives. This uses the positive definite own-row Hessian as in the first-cap proof.
3. **One uniform input, off the row.** The conditional loss is \((b_i)_+^3/(3h_{ij})\), since \(b_i<h_{ij}\). Before the factor \(q(1-q)^2\), the block of second derivatives in lengths and biases is \(O(|b_i|)\), the mixed block with angles is \(O(b_i^2)\), and the angular block is \(O(|b_i|^3)\). Thus the respective perturbation bounds on the box after the probability factor are \(O(q^{3/2}), O(q^2), O(q^{5/2})\).
4. **Exactly two uniform inputs.** After removing the probability factor \(q^2(1-q)\) common to these supports, the result is \(C^2\) on a fixed neighborhood of the unit equilateral frame. On an active row, the intercept \(b_i-h_{ij}X_j\) stays above \(-a_i\) by the margin on \(a_i-h_{ij}\). The own-uniform formula on this range uses a quadratic and a negative-part cubic, so second derivatives are continuous before integration. On the inactive row the loss is \((b_i)_+^4/(12h_{ij}h_{ik})\), from integrating on the positive triangle, so it is also \(C^2\). At unit lengths and zero biases, the resulting angular objective is
   \[
   \sum_{i=1}^3 f(-\cos\theta_i),\qquad f(d)=\frac{2d^2-d^3}{3}.
   \]
   The second derivative of one summand at \(\theta_i=2\pi/3\) is
   \[
   f''(1/2)\sin^2(2\pi/3)+f'(1/2)\cos(2\pi/3)=\frac1{24}.
   \]
   Continuity of the Hessian gives an angular lower bound \(\eta q^2 I\) on the chosen box, for \(\eta>0\) after shrinking the fixed angle neighborhood and taking \(q\) sufficiently small. All other Hessian blocks of these terms are \(O(q^2)\).
5. **Three uniform inputs.** The gradient is uniformly Lipschitz on the fixed box before the factor \(q^3\), by the clipped own-uniform risk and the bounded smooth intercepts, just as in the first-cap theorem. Hence these terms are bounded below in second variation by \(-C' q^3 I\).

Apart from the convex first term, the total second variation along a line segment, almost everywhere, is consequently at least
\[
a_0 q\|v\|^2+b_0 q^2\|\omega\|^2-C_0q^2\|v\|\|\omega\|,
\]
where \(v\) denotes the length and bias direction, \(\omega\) the angle direction, and \(a_0,b_0>0\) are independent of small \(q\). The mixed term is bounded above by \((a_0/2)q\|v\|^2+O(q^3)\|\omega\|^2\). Integrating along the segment, using the Lipschitz gradients, gives strict convexity on the joint box.

## Identification of the stationary point

At the equilateral first-cap optimizer the derivatives in lengths and biases vanish by its interior first-cap optimization. At that point, cyclic invariance gives three equal partial derivatives in the gap variables, so the angular derivative vanishes on \(\sum_i\theta_i=2\pi\). This is therefore the stationary point of the risk on the entire local box, even before imposing the cap, and strict convexity makes it unique there. It is feasible at every cap under consideration, and every global constrained optimizer lies in the box in the chosen coordinates. This proves the exact plateau and its optimizer classification. The result leaves a neighborhood of the shape switch outside its scope.

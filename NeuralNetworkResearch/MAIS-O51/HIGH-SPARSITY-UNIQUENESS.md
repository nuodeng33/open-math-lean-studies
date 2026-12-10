# O51: uniqueness in the high-sparsity mixed phase and an explicit global margin

Candidate mathematical supplement (2026-12-10), independently developed in ChatGPT. Based on the original tied two-feature model and the research state at [140589c](https://github.com/nuodeng33/open-math-lean-studies/commit/140589c10738a6475b2de49fbf76e809ba180999). The inputs have law \(S\delta_0+q\,\mathrm{Unif}[0,1]\), \(q=1-S\), and \(v=q/3-q^2/4\). The objective is \(E=L_1+I L_2+2\lambda w_1^2 w_2^2\).

## 1. Actual uniqueness, not just a limiting optimizer

**Theorem.** Fix \(I>0\) and \(0<r<\min(1,I)\), and set \(\lambda=rq/3\). For all sufficiently small positive \(q\), the global optimizer has opposite-sign nonzero weights and is unique up to simultaneous sign reversal of both weights. If \(I=1\), it has exactly equal squared magnitudes and equal biases. The biases are positive. In particular, the balanced phase exists on every fixed strictly subcritical scaled ray at equal importance.

This strengthens [SPARSE-PHASE-LIMIT.md](SPARSE-PHASE-LIMIT.md), which establishes attainment, localization, opposite signs, and convergence of the two squared magnitudes to
\[
a_0=\frac{I(1-r)}{I-r^2},\qquad d_0=\frac{I-r}{I-r^2}.
\]
Both are in \((0,1)\), and the biases tend to zero. We use that theorem for localization, not as a uniqueness assertion.

Put \(a=w_1^2,\ d=w_2^2,\ c=\sqrt{ad}>0\) for opposite weights and let \(\beta_i\) be the biases. Define
\[
\phi_a(z)=\int_0^1(x-(ax+z)_+)^2\,dx,\quad
\psi_c(b)=\int_0^1(b-cy)_+^2\,dy.
\]
The exact first-row loss is
\[
L_1=S^2(\beta_1)_+^2+
qS\{\phi_a(\beta_1)+\psi_c(\beta_1)\}
+q^2\int_0^1\phi_a(\beta_1-cy)\,dy;
\]
the second row exchanges \(a,\beta_1\) with \(d,\beta_2\).
For \(a>0\), writing \(P_a(z)=(a-1)^2/3+(a-1)z+z^2\), the three expressions for \(\phi_a\), on \(z\ge0,\ -a<z<0,\ z\le-a\), are respectively
\[
P_a(z),\quad P_a(z)+(a+1)z^3/(3a^2),\quad 1/3.
\]
The values and first partial derivatives in \(a,z\) agree at the joins. On compact sets with \(a\) bounded away from zero, the gradient is Lipschitz, by the bounded piecewise Hessians. This also holds for the integrated two-active term, uniformly for \(a,d\) in a compact positive rectangle and bounded biases.

Choose a small fixed convex box about \((a_0,d_0,0,0)\), keeping the squared magnitudes in a compact subinterval of \((0,1)\). Since \(\partial_b\phi_a(0)=a-1<0\), shrink it until that derivative is uniformly negative throughout the first-row box, and likewise for the second. For \(b\le0\), the origin and nuisance-only terms have zero bias derivative. The two-active derivative is bounded, and its factor is \(q^2\). Therefore each row's bias derivative is strictly negative for \(b\le0\) in the box for small \(q\). Every global optimizer, localized in its interior by the preceding theorem, must have positive biases. On the positive side the stationarity equation, the nonnegative derivative of \(\psi_c\), and the bounded remaining derivatives give \(0<\beta_i\le Cq\) for a common fixed \(C\). The same equation gives
\[
\frac{\beta_1}{q}\longrightarrow(1-a_0)/2,\qquad
\frac{\beta_2}{q}\longrightarrow(1-d_0)/2,
\]
using \(\psi_c'(b)=b^2/c\) when \(0<b<c\).

Now restrict to the convex squared-magnitude rectangle and \(0\le\beta_i\le Cq\), which contain every optimizer. The main quadratic part of the exact energy is
\[
E_{\rm quad}=S^2(\beta_1^2+I\beta_2^2)
+qS\{P_a(\beta_1)+I P_d(\beta_2)\}
+2rqad/3.
\]
Its squared-magnitude Hessian is
\[
\frac{2q}{3}
\begin{pmatrix}S&r\\r&IS\end{pmatrix}.
\]
Because \(r^2<I\), the matrix is uniformly positive definite for small \(q\). The bias Hessian is uniformly positive definite; the mixed block is \(O(q)\). By the elementary inequality \(2|xy|\le\eta x^2+y^2/\eta\), the Hessian quadratic form is bounded below by \(\gamma(q\|\Delta(a,d)\|^2+\|\Delta(\beta_1,\beta_2)\|^2)\) for some \(\gamma>0\) independent of small \(q\). On this box, \(\psi_c(b)=b^3/(3c)\) has Hessian \(O(q)\), since \(c\) stays positive and \(b=O(q)\). Its prefactor \(qS\) makes its gradient Lipschitz constant \(O(q^2)\). The two-active terms have the same \(O(q^2)\) bound by the integrated \(\phi\) formulas. Thus all omitted terms together change the quadratic lower bound along any line segment by at most \(Kq^2\|\Delta(a,d,\beta_1,\beta_2)\|^2\). For sufficiently small \(q\) the entire energy is strictly convex on the box. All global minimizers lie there, so there is precisely one quadruple of squared magnitudes and biases. The two simultaneous weight signs are the only ambiguity. For \(I=1\), exchanging the feature labels preserves the energy and forces \(a=d,\beta_1=\beta_2\) by uniqueness. This proves the theorem.

## 2. Analytic symmetric branch and next-order corrections

Fix \(I=1,\ 0<r<1\). Write \(a=d\), \(c=a\), \(\beta_1=\beta_2=\beta\). For \(0<\beta<a\) the double-uniform integral is exactly
\[
\Phi(a,\beta)=\frac{(a-1)^2}{3}+(a-1)(\beta-a/2)
+\beta^2-a\beta+a^2/3-\frac{(a+1)(a-\beta)^4}{12a^3}.
\]
This follows by integrating the preceding \(\phi\) formula at \(z=\beta-ay\). The exact balanced energy is
\[
E=2\left[S^2\beta^2+qS\left(P_a(\beta)+\frac{\beta^3}{3a}\right)+q^2\Phi(a,\beta)\right]+2rq a^2/3 .
\]
Put \(\beta=q b\), \(G=E/(2q)\). The displayed rational expression extends analytically to a neighborhood of \(q=0,\ a=1/(1+r),\ b=r/[2(1+r)]\). The stationary system is \(G_a=0,\ G_b/q=0\), with the second equation extended across \(q=0\). Its limiting equations are \(2((1+r)a-1)/3=0,\ 2b+a-1=0\), and its Jacobian determinant in \(a,b\) is \(4(1+r)/3\). The implicit function theorem therefore supplies a unique analytic branch through that point. By the localization, bias limits and uniqueness in section 1, this branch is the actual global solution at sufficiently small positive \(q\).

Expanding gives
\[
a(q)=\frac1{1+r}+\frac{1-11r}{8(1+r)^2}q+O(q^2),\qquad
\beta(q)=\frac{r}{2(1+r)}q+O(q^2),
\]
\[
V_q=\frac{2r}{3(1+r)}q+
\frac{(2-r)(3r+1)}{6(1+r)^2}q^2+O(q^3).
\]
Indeed \(G=G_0+qG_1+O(q^2)\), where \(G_0=((a-1)^2+ra^2)/3\) and
\(G_1=b^2+(a-1)b-(a-1)^2/3+\Phi(a,0)\).
At \(b=(1-a)/2\) this becomes \(-(2a-3)(3a-1)/12\). Differentiating the profiled coefficient and dividing by \(G_0''\) yields the first correction to \(a\). These identities and the stationary Jacobian are checked by the companion script.

## 3. Explicit upper margin for the global disappearance threshold

The existing [WEIGHTED-BOUNDARY.md](WEIGHTED-BOUNDARY.md) proves an unevaluated strict margin below \(B=\min(1,I)v\). Here is one evaluated, conservative uniform margin, including \(I=1\). Let \(m_0=\min(1,I)\) and
\[
K(q,S)=q^3(37+1083S)/12000000.
\]
For every \(I>0,\ 0<S<1\), only best pure storage globally minimizes when
\[
\lambda\ \ge B-m_0 K(q,S)/4 .
\]
The right side is positive and exceeds \(B/2\), since \(K<2v\). Thus this supplies a strict explicit upper bound on \(\lambda_{\rm pure}\); for unequal importances take the better of this and existing bounds.

Proof: a mixed global minimizer of value at most \(B\), at such a \(\lambda\), has \(c=|w_1w_2|\le1\), by its penalty, and \(L_1+L_2\le v\). By the [sign theorem](GLOBAL-STRUCTURE.md#1-sign-theorem), its cross term is negative. At least one row has risk \(L_i\le v/2\le q/6\). For that row set \(p(x)=(a x+b)_+\), its predictor at nuisance input zero. If \(p(9/10)\le1/10\), monotonicity in \(x\) and the negative cross term imply loss at least
\[
q\int_{1/10}^{9/10}(x-1/10)^2dx=64q/375>q/6,
\]
a contradiction. For every uniform own input \(x\ge9/10\), the gate therefore remains active throughout \(0\le y\le1/10\), since \(c\le1\). Consequently \(g(y)=\mathbb E_X(aX+b-cy)_+\) is nonincreasing, and
\[
g(y_1)-g(y_2)\ge(qc/10)\{\min(y_2,1/10)-\min(y_1,1/10)\}
\]
for \(0\le y_1\le y_2\le1\), by integrating this active mass and using monotonicity on the remainder. For uniform \(U\), the mean and variance of \(Z=\min(U,h)\) with \(h=1/10\) are \(h-h^2/2,\ h^3/3-h^4/4\). The independent-copy variance identity and the mixture variance decomposition then give
\[
\operatorname{Var}_Y g(Y)
=q\operatorname{Var}_U g(U)+Sq(g(0)-\mathbb E_Ug(U))^2
\ge c^2 K(q,S).
\]
Independently, with \(A=\min(a,1)\), the conditional residual \(X-(aX+b-cY)_+\) has variance at least \(v(1-A)^2\) at every fixed \(Y\), by the increment bound. Keeping the variance of its conditional mean as well proves \(L_i\ge v(1-A)^2+c^2K\). Apply the ordinary conditional bound in the other row. If \(D\) is its capped squared magnitude, then \(AD\le c^2\) and
\((1-A)^2+(1-D)^2+2c^2\ge1\).
The weighted objective is therefore at least
\[
B + [m_0 K-2(B-\lambda)]c^2\ \ge B+m_0 Kc^2/2>B.
\]
This contradiction excludes all mixed global minimizers, proving the assertion.

## Status

New exact high-sparsity uniqueness and symmetric analytic branch, plus a quantitative global upper margin. These do not determine the transition layer \(r\to\min(1,I)\), the full finite-sparsity phase surface, or all equal-importance symmetry-breaking regions. Classical candidate proofs; arithmetic and symbolic identities checked in Python/SymPy, no end-to-end Lean verification or external review claimed.

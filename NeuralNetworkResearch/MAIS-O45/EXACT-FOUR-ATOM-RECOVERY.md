# O45: exact four-atom axis recovery at high sparsity

Candidate mathematical supplement (2026-12-10), independently developed in ChatGPT. Uses the original signed-axis source \(W^*=(e_1,-e_1,e_2,-e_2)\), with the same population dictionary objective, nonnegative codes, and column norm bound as [PROOF.md](PROOF.md) and [PLANAR-RECOVERY.md](PLANAR-RECOVERY.md). Write \(q=1-S\), \(\tau=\alpha/2\), and \(h=(X_1-X_2,X_3-X_4)\). We treat \(0<\tau<1\).

**Theorem.** For each fixed \(0<\tau<1\), at width \(d=4\) and all sufficiently high sparsities \(S<1\), the only globally optimal dictionaries are permutations of the four unit signed coordinate axes. In particular, recovery is exact, not merely within a prescribed fixed tolerance. One explicit case is \(\alpha=1,\ S=99999/100000,\ d=4\).

This does not assert exact recovery at every sparsity or at widths greater than four. Section 3 gives a separate sufficient approximate-recovery bound for every \(d\ge4\), improved especially near \(\alpha=0\).

## 1. Localization and uniform angular curvature

Use the gain
\[
G_D(h)=\max_{z\ge0}\{2\langle h,Dz\rangle-\|Dz\|^2-2\tau\|z\|_1\}.
\]
Minimizing the original dictionary loss is equivalent to maximizing its expectation. Let \(D_0\) consist of the four signed axes. For \(d=4\), choose
\[
\delta=\min\left(1/10,\ \tau/4,\ \sqrt{(1-\tau)/(1+3\tau)}\right)>0,\qquad
p=\cos\delta.
\]
The existing high-sparsity theorem in [PROOF.md](PROOF.md#1-antipodal-warm-up-an-explicit-uniform-high-sparsity-recovery-region) applied with tolerance \(1-p<1/4\) localizes every optimum to the four disjoint angular caps of radius \(\delta\), provided
\[
S^3\{(1-\tau)^3-(1-\tau/p)_+^3\}>q(2S+1)^2. \tag{1}
\]
The left bracket is strictly positive. The strict width improvement and unit-norm argument of [PLANAR-RECOVERY.md](PLANAR-RECOVERY.md#1-active-directions-separate-by-quadrant-above-unit-threshold) uses only \(\tau<\sqrt2\) for that part of the argument: any finite dictionary misses an input direction of norm greater than \(\tau\) on an open positive-density set, so one more atom strictly improves its value. Hence every atom in an optimum is indispensable and has unit length. After permuting, write the four atoms as \(u_j=R_{\theta_j}e_j^*\), where \(e_j^*\) are the cyclically ordered signed axes, \(|\theta_j|\le\delta\), and \(R_\theta\) denotes planar rotation.

Set \(\Theta^2=\sum_j\theta_j^2\), and define the interpolating dictionary \(D(t)\) with columns \(R_{t\theta_j}e_j^*\), \(0\le t\le1\). For a fixed \(h\in[-1,1]^2\) the code optimizer exists in a common compact set since \(\|z\|_1\le\|h\|^2/(2\tau)\le1/\tau\). Let \(y=h-D(t)z\). The KKT conditions give \(u_j\cdot y\le\tau\), with equality for each positive coefficient, and
\[
\langle y,D(t)z\rangle=\tau\|z\|_1\ge0.
\]
In particular \(\|y\|,\|D(t)z\|\le\|h\|\le\sqrt2\). There are at most two active atoms, since the line \(u\cdot y=\tau>0\) intersects the unit circle in at most two points. Opposite-labelled atoms cannot both be active: their sum has norm at most \(2\delta\), whereas its dot product with \(y\) would be \(2\tau>2\delta\sqrt2\). Every adjacent pair has Gram eigenvalues at least \(1/2\), since the absolute inner product is bounded by \(2\delta\le1/5\). Any positive support therefore consists of linearly independent columns. Strict convexity in the represented vector makes that vector unique; the active KKT line and independence then make the code unique. Also \(\|z\|\le2\) on each support by the Gram bound.

The value \(G(t)=G_{D(t)}(h)\) is continuously differentiable with \(G'=2y\cdot D'z\): uniqueness and the compact code bound give continuity of the code, and evaluating the old and new maximizers gives the envelope derivative. On an interval with positive support \(A\) fixed, the positive coefficients satisfy
\[
z_A=(D_A^\top D_A)^{-1}(D_A^\top h-\tau{\bf1}).
\]
All possible supports are empty, singletons or adjacent pairs. Their candidate formulas and KKT inequalities are analytic in \(t\) on a neighborhood of \([0,1]\), since the relevant Gram determinants are bounded away from zero. A finite partition suffices for fixed-support formulas: each of the finitely many analytic sign functions has finitely many zeros on this compact interval or is identically zero. On each open partition interval, use the applicable formula. For the empty support the derivative is zero. Otherwise \(\|D_A\|\le\sqrt2,\ \|D_A'\|\le\Theta,\ \|D_A''\|\le\Theta^2\) in operator norm. Differentiating the support equation gives
\[
\|z_A'\|\le2(\sqrt2+4\sqrt2)\Theta=10\sqrt2\Theta,\qquad
\|y'\|\le22\Theta.
\]
Differentiating the envelope derivative now yields
\[
|G''|\le(128+4\sqrt2)\Theta^2<136\Theta^2.
\]
Continuity of \(G'\) across the finite support joins implies the uniform Taylor estimate
\[
|G(1)-G(0)-G'(0)|\le68\Theta^2. \tag{2}
\]

On the off-axis event \(h_1h_2\ne0\), the first variation at \(D_0\) has expectation zero. Indeed at \(D_0\) the code of signed axis \(e_j^*\) is \((h\cdot e_j^*-\tau)_+\) and the residual is the coordinatewise clamp of \(h\) to \([-\tau,\tau]\). The \(j\)-th angular derivative is \(2z_j\, y\cdot R_{\pi/2}e_j^*\). Reflection in that axis preserves the input law and off-axis event, preserves \(z_j\), and negates the perpendicular residual. This proves the cancellation separately for every column. Each coordinate of \(h\) has atom \(S^2\) at zero and density \(q(1-q|x|)\) on \((-1,1)\); the coordinates are independent. Thus the off-axis event has probability \((1-S^2)^2\le4q^2\), and (2) gives
\[
\mathbb E[(G_D-G_{D_0})(h){\bf1}_{h_1h_2\ne0}]
\le272q^2\Theta^2. \tag{3}
\]

## 2. Strict axis advantage and the exact conclusion

For \(h=x e_j^*,\ 0<x<1\), put \(p_j=\cos\theta_j\). The largest signed projection of any dictionary atom onto this axis is exactly \(p_j\), because \(\delta\le1/10\). For represented scalar component \(s=e_j^*\cdot Dz\ge0\), the code obeys \(\|z\|_1\ge s/p_j\) and \(\|Dz\|\ge s\). A negative \(s\) cannot give positive gain. Maximizing the scalar upper bound proves
\[
G_D(xe_j^*)\le(x-\tau/p_j)_+^2,\qquad
G_{D_0}(xe_j^*)=(x-\tau)_+^2.
\]
Our choice of \(\delta\) ensures \(p_j\ge4\tau/(1+3\tau)\) (use \(\cos\theta\ge1-\theta^2/2\)). For \(x\in[(1+\tau)/2,1]\) both displayed positive parts are positive. The difference of the squares is
\[
\tau(1/p_j-1)(2x-\tau-\tau/p_j)
\ge3\tau(1-\tau)\theta_j^2/16,
\]
using \(1-\cos\theta_j\ge\theta_j^2/4\) for \(|\theta_j|\le1/10\). Along each positive signed half-axis the density is \(qS^2(1-qx)\ge qS^3\). Integrating over the indicated interval and summing the four disjoint half-axes yields a gain advantage for \(D_0\) of at least \(3qS^3\tau(1-\tau)^2\Theta^2/32\). At the origin every gain is zero. Combining with (3), if
\[
q<3S^3\tau(1-\tau)^2/8704, \tag{4}
\]
then every localized dictionary with \(\Theta>0\) has strictly worse expected gain than \(D_0\). Conditions (1) and (4) both hold for sufficiently small \(q>0\) at fixed \(0<\tau<1\). Every global optimum is localized by (1), hence must have \(\Theta=0\). This proves exact recovery.

For \(\tau=1/2,\ S=99999/100000\), one has \(\delta=1/10\) and \(\cos\delta<1991/2000\) by the alternating Taylor bound. Replacing \(p\) by \(1991/2000\) decreases the left bracket of (1), and even this rational lower bound satisfies the strict inequality. Inequality (4) also holds. Both are checked in the companion rational script. The example therefore does not depend on an unquantified asymptotic threshold.

## 3. An improved all-width sufficient recovery bound for small penalty

This second argument allows any \(d\ge4\), with extra zero columns in \(D_0\). For an angular tolerance described by \(\kappa=1-\min(\varepsilon,1/4)\), define
\[
J_q(u)=\int_0^1(1-qx)(x-u)_+^2\,dx
=\frac{(1-qu)(1-u)_+^3}{3}-\frac{q(1-u)_+^4}{4}\quad (u\ge0).
\]
If a dictionary fails recovery, at least one of the four disjoint smaller caps is missing. The scalar projection bound gives its expected gain deficit on that half-axis relative to \(D_0\) of at least \(qS^2[J_q(\tau)-J_q(\tau/\kappa)]\); on every other half-axis \(D_0\) is no worse.

For an off-axis input let \(x=|h_1|,\ y=|h_2|,\ \rho=\sqrt{x^2+y^2}\). The oracle gain is \((\rho-\tau)_+^2\); the axis dictionary's gain is \((x-\tau)_+^2+(y-\tau)_+^2\). Their difference is at most \(2\tau(x+y-\rho)\). To check this, use \(t^2-(t-\tau)_+^2=2\tau t-\tau^2+(\tau-t)_+^2\). If \(\rho<\tau\) both gains are zero. Otherwise, if either coordinate is at least \(\tau\), the two positive-part correction squares sum to at most \(\tau^2\). If both are below \(\tau\), the same inequality follows from \(x+y\ge\rho\ge\tau\), because \((\tau-x)+(\tau-y)\le\tau\). This proves the bound in all cases.

Using \(\rho\ge(x+y)/\sqrt2\), independence, and \(\mathbb E|h_1|=q(1+2S)/3\), the expected off-axis deficit of \(D_0\) relative to the oracle is at most
\[
\frac{4\tau}{3}(1-1/\sqrt2)q^2(1+2S)(1+S).
\]
Therefore every optimal dictionary recovers whenever
\[
S^2[J_q(\tau)-J_q(\tau/\kappa)]
>\frac{4\tau}{3}(1-1/\sqrt2)q(1+2S)(1+S). \tag{5}
\]
A simpler sufficient inequality replaces the left side by
\(S^3[(1-\tau)^3-(1-\tau/\kappa)_+^3]/3\).
Unlike the previous second-moment bound, the right side in (5) vanishes linearly with \(\tau\), as does the left side at fixed \(S,\kappa\). In particular there is a high-sparsity interval, depending on the tolerance, in which the all-width recovery conclusion holds for all sufficiently small positive penalties. One may use whichever of (5) and the earlier bound is stronger at the specified parameters.

## Status

Classical candidate theorem, plus a separate explicit sufficient all-width recovery inequality. The original full finite-width phase diagram remains open. The proof depends on the cited localization and unit-column results. Arithmetic and symbolic identities are checked in the companion script; the analytic proof is not end-to-end Lean formalized or independently externally reviewed.

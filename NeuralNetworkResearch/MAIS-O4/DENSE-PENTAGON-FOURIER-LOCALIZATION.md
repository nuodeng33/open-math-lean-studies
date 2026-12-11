# Efficiency Fourier coordinates at the dense pentagon cap

At the dense pentagon cap \(c=\cos(\pi/5)\), five nonzero columns occupy the regular projective pentagon. Write \(\ell_i\) for their squared norms after rescaling the planar frame to have trace two. A model that matches the four-column trial must satisfy the necessary gain inequality
\[
\sum_i\Delta_i>D/12+272/10^6,\qquad D=2-\sum_i p_i,
\]
where \(p_i\) is the row efficiency and \(\Delta_i\) can be bounded by the independent-amplitude excess gain. The prior comparison places a competitive pentagon in \(0.005<\rho<0.05\), where \(1\pm\rho\) are the normalized frame eigenvalues. [Initial bounds and inner exclusion](DENSE-PENTAGON-CAP.md) · [Outer localization](DENSE-PENTAGON-OUTER-LOCALIZATION.md)

## 1. Four shape coordinates

Let \(\theta_i=i\pi/5\) and \(v_i=(\cos 2\theta_i,\sin 2\theta_i)\). Define \(u\) by the normalized frame \(I+M(u)\), where
\[
M(z)=\begin{pmatrix}\Re z&\Im z\\ \Im z&-\Re z\end{pmatrix}.
\]
Here a vector in the plane is identified with its complex coordinate when it occurs as the argument of \(M\). Thus \(|u|=\rho\). The efficiency identity \(\ell_i=p_i(1+u\cdot v_i)\) and the length identities \(\sum_i\ell_i=2\) and \(\sum_i\ell_i v_i=2u\) give
\[
b=Au,\qquad D=u^\top Au,\qquad
b=\sum_i p_i v_i,\qquad A=2I-\sum_i p_i v_i v_i^\top.
\]
Let \(z=\sum_i p_i e^{4\mathrm i\theta_i}\) and \(\xi=\arg z\). Then \(A=(1+D/2)I-M(z)/2\). After a cyclic permutation and reflection, one may use \(0\le\xi\le\pi/5\). If \(z=0\), choose any such \(\xi\). Write \(u=\rho e^{\mathrm i(\xi/2+\psi)}\). The efficiency inversion is
\[
\begin{aligned}
D&=\frac{\rho^2}{1-\rho^2/2}\left(1-\frac{|z|}{2}\cos 2\psi\right),\\
e^{-\mathrm i\xi/2}b
 &=\rho\left[(1+D/2-|z|/2)\cos\psi+\mathrm i(1+D/2+|z|/2)\sin\psi\right],\\
p_i&=\frac{2-D+2b\cdot v_i+2\Re(z e^{-4\mathrm i\theta_i})}{5}.
\end{aligned}
\]
The last line is inversion of the five-point discrete Fourier transform.

One can parametrize the allowed \(z\) by a tight polygon. The entries
\[
w_i=\frac{p_i+(D+2|b|-2b\cdot v_i)/5}{1+|b|}
\]
are nonnegative, sum to two, and have vanishing first harmonic and second harmonic \(z/(1+|b|)\). The tight polygon's maximal harmonic modulus is \(K=\sqrt5-1\). Therefore
\[
|b|\le \rho(1+D/2+|z|/2)
\le \rho(1+D/2+K/2)+\rho K|b|/2 .
\]
The earlier bound \(D<0.0013555441\) implies \(|b|<(42/25)\rho\) for \(\rho\le0.05\). For a slab ending at \(\rho_+\), set \(\gamma=1+(42/25)\rho_+\). The harmonic \(z/\gamma\) also belongs to the tight polygon because the polygon is convex and contains zero. The nonnegative tight weight at index \(4\) imposes
\[
|z|\cos(\pi/5-\xi)\le\gamma .
\]
Use \(r\in[0,1]\) with \(|z|=\gamma r/\cos(\pi/5-\xi)\). The four coordinates are \(\rho,\psi,r,\xi\).

## 2. Interval cover

The verifier uses \(\tan(\xi/2)\in[0,13/40]\) and splits \(\psi\) into four quadrants, each parametrized by the tangent of half the angle measured from its quadrant origin. These tangents have intervals in \([0,1]\), where their cosine and sine are monotone rational functions. It evaluates
\[
\frac{\cos(\xi-4\theta_i)}{\cos(\pi/5-\xi)}
\]
at the sector interval endpoints. This quotient is a ratio of affine functions of \(\tan\xi\) with constant-sign derivative and a positive denominator throughout the enlarged sector. At index \(4\) the quotient is \(-1\). The coordinate projections in the frame rotated by \(\xi/2\) also use endpoint hulls. The only interior trigonometric extrema possible in the enlarged sector are the support cosine maximum \(1\) and the index-\(4\) sine minimum \(-1\). Both occur at \(\xi=\pi/5\), and the verifier includes them whenever the angle interval can contain that point.

With \(\rho,\xi,\psi\) fixed, the formulas make \(D,b,p_i\) affine in \(r\). When a row's radial coefficient has a definite sign, inversion of the interval \(0\le p_i\le0.93\) contracts the admissible radii. The verifier then intersects the natural and affine interval evaluations of each efficiency and contracts the results by \(\sum_i p_i=2-D\). The length identities give a further necessary contraction using \(\sum_i\ell_i=2\).

For every surviving box, the one-percent row caps of the outer checker bound the total gain. When that sum exceeds the required gain, the checker may propose smaller caps for the actual off-coefficient ratios, using
\[
u_{ij}=|\cos(\theta_i-\theta_j)|\sqrt{\ell_j/\ell_i}.
\]
Rows with \(\ell_i\le0.09\) contribute no excess, and the remaining branch of each proposed row cap can use \(p_i\ge 0.09/(1+\rho_+)\). For this active branch put \(\lambda=(1-p)/p\le32/3\). The centered nuisance variance is \(\lambda/12\). At \(\beta\ge0\), the positive part \(D_+=(-\beta-N)_+\) is at most \(\sqrt{\lambda}\), and symmetry gives \(J_2=\mathbb E[D_+^2]\le\operatorname{Var}(N)/2\). It follows that \(M=\mathbb E[D_+^3]/3\le\sqrt{\lambda}\operatorname{Var}(N)/6<\operatorname{Var}(N)\). Thus the extended denominator \(H=(\beta+1/2)^2+1/12+\operatorname{Var}(N)-M\) stays positive throughout the positive-intercept maximization.

The row bound is verified by outward interval enclosure of the positive-intercept profile. At its two endpoints, the checker uses the same row bound directly. At an interior maximum, set \(\alpha=\beta+1/2\) and \(\sigma=\beta-(1/p-1)/2\). Expanding the existing stationarity equation for \(C^2/H\) cancels the two large affine terms:
\[
\begin{aligned}
\Phi
 &=C'H-CH'/2\\
 &=-\sigma/12-\tfrac12\bigl[(\alpha+1)M+(H+C)J_2\bigr].
\end{aligned}
\]
Indeed \(C=\alpha/2+1/12+M/2\), \(H=\alpha^2+1/(12p)-M\), and \(H/2-C\alpha=-\sigma/12-(\alpha+1)M/2\). This gate discards an intercept box when the interval for \(\Phi\) excludes zero and the box is strictly interior.

The same formula permits \(\sigma\le0\) for every positive-gain maximizer. Any stationary point satisfies it, the endpoint \(\beta=0\) satisfies it directly, and the region at or beyond the upper nuisance support has only the affine gain. For \(p\ge11/20\) the verifier additionally brackets the maximizer using a monotone stationary equation. Put \(J_1=\mathbb E[D_+]\) and \(J_0=\mathbb P(-N>\beta)\). Differentiation gives
\[
\Phi'
=-\frac1{12}-\frac M2
+\left(\frac12-\alpha-\frac{J_2}{2}\right)\frac{J_2}{2}
+(H+C)J_1
\ \le\ -\frac1{12}+B(\beta)J_1 ,
\qquad
B(\beta)=\alpha^2+\alpha/2+1/(12p)+1/12.
\]
The centered nuisance has a symmetric density decreasing on the positive half-line. Convolution with a centered uniform preserves this property because its derivative at a positive argument is proportional to the difference of the original density at the two translated arguments. Its positive support ends by \(\sqrt{\lambda}\), by Cauchy–Schwarz on the four coefficient magnitudes. Above threshold \(\beta\), a decreasing density on that remaining support has conditional mean residual at most \((\sqrt{\lambda}-\beta)/2\), by pairing points across the midpoint. Thus \(J_1\le (\sqrt{\lambda}-\beta)J_0/2\), and \(J_1'=-J_0\) gives \((B J_1)'\le0\), since \(B'(\sqrt{\lambda}-\beta)\le2B\). The latter inequality follows by expanding the difference as
\[
4\beta^2+(9/2-2\sqrt{\lambda})\beta+4/3+\lambda/6-(3/2)\sqrt{\lambda}>0
\]
when \(\lambda\le9/11\) and \(\beta\ge0\).

The layer-cake representation of the symmetric decreasing density makes it a mixture of centered uniforms on intervals \([-R,R]\). In that representation \(\mathbb E R^2=3\operatorname{Var}N=\lambda/4\), so \(J_1(0)=\mathbb E R/4\le\sqrt{\lambda}/8\). It follows that
\[
B(\beta)J_1(\beta)\le B(0)J_1(0)\le\frac{97}{132}\frac{\sqrt{9/11}}8<\frac1{12}.
\]
Consequently \(\Phi\) strictly decreases throughout the positive-intercept profile for these rows. Evaluating it at a fixed intercept with interval-enclosed coefficients gives a uniform lower bound on the maximizing intercept if positive, or a uniform upper bound if negative. The endpoint zero remains available if its derivative is nonpositive.

Every leaf is accepted by geometric infeasibility or by a gain bound strictly below the necessary inequality. The verifier uses interval-enclosed arithmetic for these decisions. The nominal row profiles only propose budgets, and the bisection order only determines runtime.

## 3. Replay

~~~text
node NeuralNetworkResearch/MAIS-O4/verify_dense_pentagon_fourier.cjs
~~~

The default replay verifies the 93 one-percent row caps in 20,611 interval cells and exhausts the following five closed slabs. It exits with status zero.

| Anisotropy \(\rho\) | Boxes checked | Infeasible leaves | Row-cap leaves | Profile leaves | Open boxes |
| --- | ---: | ---: | ---: | ---: | ---: |
| \([0.040,0.050]\) | 932 | 34 | 345 | 89 | 0 |
| \([0.030,0.040]\) | 5,912 | 83 | 852 | 2,023 | 0 |
| \([0.020,0.030]\) | 16,542 | 120 | 1,169 | 6,984 | 0 |
| \([0.010,0.020]\) | 29,444 | 118 | 460 | 14,146 | 0 |
| \([0.005,0.010]\) | 11,042 | 0 | 146 | 5,377 | 0 |
| Total | 63,872 | 355 | 2,972 | 28,619 | 0 |

Together with the prior inner and outer certificates, these five abutting slabs exclude every competitive five-nonzero fit at the dense pentagon cap. The optional arguments are slab endpoints in thousandths, followed by an optional box limit. A run with open boxes exits with an error.

## 4. Consequences of the full dense exclusion

Put \(h=\cos(\pi/5)\) and \(T=1/4-272/10^6\). The verified cover gives \(L_0\ge T\) for all five-nonzero fits at \(h\). The use of optimizing bias and common scale in the earlier compact reduction is justified even for a fixed all-five shape. The conditional own-row bound is larger than \(1/4\) when a squared column length is at least \(15\). Hence every fit with \(L_0<T\) has all squared lengths below \(15\), every Gram entry has magnitude at most \(15\), and its biases can be clamped to \([-75,77]\) without increasing its risk. An excessively negative bias always gives zero. A bias above \(77\) would give loss at least one on its row. Minimizing over the common scale of the fixed shape and the biases on this compact set attains a loss below \(T\). The scale is positive because the zero-scale loss is at least \(5/12\), and the strict length bound makes the minimum an interior scale optimum. The earlier compact reduction therefore applies to a minimizing configuration of the same shape. [Conditional own-row bound](ATTAINMENT-AND-PLANAR-JUMPS.md#1-a-common-compact-search-domain)

### Rounding the cap to the regular pentagon cap

For a fit on five features with \(a_i\le16\), loss at most \(1/4\), and cap \(c=h+d\le.82\), its projective gaps can be moved to cap \(h\), increasing the loss by at most \(3000d+9000000d^2\) under any input law on \([0,1]^5\). Order the projective angles of the \(k\ge2\) nonzero columns in an interval of length \(\pi\). Their gaps sum to \(\pi\) and are at least \(\arccos c\). To raise every gap to at least \(\arccos h\), transfer angle from the gaps with excess. The total transfer is at most \(k(\arccos h-\arccos c)\le10d\), by the mean value theorem on this cap range. Keeping one angle fixed, reconstruct the columns with their original orientation signs and lengths. Each angle moves by at most the total transfer. For \(k\le1\) the fit is already feasible at \(h\).

The diagonal of the Gram stays fixed and each off entry moves by at most \(16\cdot20d=320d\). ReLU is 1-Lipschitz, so the prediction change in Euclidean norm is bounded pointwise by \(\sqrt5\cdot4\cdot320d<3000d\) for \(d>0\). The triangle inequality for the loss norm, which starts at at most \(1/2\), yields the asserted loss bound.

This gives an explicit right interval \(h\le c\le h+10^{-11}\) with \(L_0\ge T-10^{-7}\) for all five-nonzero fits. Any fit violating that bound has \(a_i<15\) by the dense own-input bound above. Rounding to \(h\) keeps all five columns nonzero and increases its loss by less than \(10^{-7}\), contradicting the verified lower bound at \(h\).

This comparison also persists on the explicit sparsity interval \(0\le S\le10^{-8}\). Keep the fixed square trial and set the fifth bias to \(1/2\). Its dense loss, including the fifth feature, is smaller than \(T-6\cdot10^{-7}\). In the square trial formula the required rational comparison is
\[
\frac{2(1+a)d^5}{60a^2g^2}>\frac{18526}{60000000},\qquad
a=\frac{9117}{11000},\quad g=\frac{3039}{11000},\quad d=\frac{4239}{22000}.
\]
Each of its first four outputs is at most \(6/5\) on \([0,1]^5\). Their maximum affine scores are bounded by the corresponding dense means plus half the absolute Gram-row sums. The fifth constant output has pointwise error at most \(1/4\), so the total pointwise squared error is below \(8\). With \(q=1-S\), the event that all five inputs are active has probability \(q^5\) and conditional loss equal to the dense loss. Thus the fixed trial costs less than
\[
q^5(T-6\cdot 10^{-7})+8(1-q^5),
\]
whereas every five-nonzero fit in the cap interval costs at least \(q^5(T-10^{-7})\). Here \(8(1-q^5)\le40S\le4\cdot10^{-7}<q^5(5\cdot10^{-7})\). [Four-column square trial](DENSE-SECOND-CAP.md#four-feature-trial) · [Lean-checked all-active transfer bounds](../Formal/MAISSparseUniform.lean)

Let \(P_k(S,c)\) be the optimal capped loss in the planar problem with \(k\) features. For \(S\in[0,10^{-8}]\) and \(c\in[h,h+10^{-11}]\), the strict comparison forces
\[
P_5(S,c)=P_4(S,c)+q/3-q^2/4 .
\]
Indeed, a zero column removes the corresponding input from the other rows and permits its own row to use the constant prediction \(q/2\). At the cap \(h\) there is no jump from the left. For any optimal fit with \(k\le4\) nonzero columns, interpolate its projective gaps toward equal gaps \(\pi/k>\pi/5\), keeping its lengths and choosing the signs continuously. The resulting fits have caps strictly below \(h\) and converge in loss to the optimum at \(h\). For \(k\le1\) the fit already works at every cap.

The [padding-stability comparison](DENSE-FIVE-CRITICAL-CAP.md) uses this exclusion to prove \(c^*(m,2,S)>\cos(\pi/5)+10^{-11}\) for every \(m\ge5\) and \(0\le S\le10^{-25}\).

## 5. An algebraic endpoint of the dense no-jump interval

Below \(h\), planar packing permits at most four nonzero columns. Thus the left limit of \(P_5(S,c)\) at \(h\) is \(P_4(S,h)+v(S)\), by the same projective-gap interpolation for four or fewer nonzero columns. The third-cap jump is therefore
\[
J_5(S)=P_4(S,h)+v(S)-P_5(S,h).
\]
At fixed \(h\), both optimal losses are continuous in \(S\in(0,1)\) by the common compact domain. The [semialgebraic loss construction](PROOF.md#1-general-semialgebraicity) makes \(J_5\) semialgebraic over the real algebraic numbers because \(h\) is algebraic. This proof gives \(J_5(S)=0\) through \(S=10^{-8}\), whereas the [sparse pentagon witness and four-row bound](ATTAINMENT-AND-PLANAR-JUMPS.md#an-explicit-third-packing-jump-through-q425) give \(J_5(S)>0\) for \(S\ge21/25\).

The connected component of the zero set containing \((0,10^{-8}]\) has an algebraic upper endpoint \(S_3\in[10^{-8},21/25)\). Its endpoint still has zero jump by continuity. Since the zero set is a finite union of intervals and points, the jump is strictly positive on a right neighborhood of \(S_3\). The same endpoint applies for every planar \(m\ge5\), since near \(h\) an \(m\)-feature model can store at most five columns and hence \(P_{m,2,S}(c)=P_5(S,c)+(m-5)v(S)\).

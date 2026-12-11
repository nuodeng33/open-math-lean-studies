# Dense competitive localization at the five-line cap

Let $h=\cos(\pi/5)$. At $S=0$ a model with five nonzero columns at cap $h$ has five equal projective gaps. The exact square-cap four-column trial with one dropped feature has loss below $1/4-272/10^6$ and is feasible strictly below $h$. This note localizes all competitive five-column fits and excludes all their tight and near-tight geometries. The remaining anisotropic region is recorded at the end. [Square-cap trial](DENSE-SECOND-CAP.md#four-feature-trial) · [Five-line packing](ATTAINMENT-AND-PLANAR-JUMPS.md#an-explicit-third-packing-jump-through-q0173)

## 1. Four-nuisance row envelopes

For a dense row normalize its positive own coefficient to one and reflect the uniform partners to positive off magnitudes. Let $u_j$ denote those magnitudes, $N=\sum_j u_j(Y_j-1/2)$ its independent centered nuisance, $\beta$ the normalized centered intercept, and $p=1/(1+\sum_j u_j^2)$ its efficiency. The unrectified least-squares gain is $F_{\rm aff}=1/4+p/12$. The verifier bounds the excess independent-amplitude row gain $\Delta$ by
$$
\Delta\le\min(0.00018,0.00023p).
$$

To obtain the envelope, let $J_m(t)=\mathbb E[(t+N)_+^m]$. At fixed $\sum u_j^2$, $J_3(t)$ increases under equalization of the squared coefficients for every $t$. The analogous $J_2(t)$ increases for $t\le0$ and decreases for $t\ge0$. Indeed for a pair and $t\le0$ the antiderivative formula reduces to a secant slope of $(\sqrt z/2+t)_+^{m+2}$. Its derivative is convex for both $m=2$ and $m=3$, giving the equalization inequality. For the cubic moment, the difference $J_3(t)-J_3(-t)$ depends only on variance, so the comparison applies to any conditional shift from the other partners. For the square moment the pairwise difference under equalization is odd in $t$, nonnegative for $t\le0$. Conditioning on the remaining symmetric unimodal nuisance preserves the sign after averaging: for $t\le0$ the contribution of positions $\pm x$ is proportional to $f(-x-t)-f(x-t)\ge0$ when $f$ is its even density. This includes the zero-noise case by continuity. Repeated pairwise equalization maximizes these moments with equal coefficients in their respective regimes, and concentration in one coefficient gives the opposite extreme. [Secant-slope method](DENSE-TIED-PROFILE.md#5-competitive-rows-clip-only-below-own-input-25)

Write $x=\sqrt{\sum u_j^2/4}$ and $t=1/x$, and divide the normalized score by $x$. The own coefficient is now $t$, and the variance of the nuisance is $1/3$. Let $b=\beta/x$. In these units the unrectified moments are $C_0=t/3+b/2$ and $H_0=(b+t/2)^2+(t^2+4)/12$. Write $M_2$ for the exact negative-square score moment. The exact own mixed negative moment is
$$
\mathbb E[X(tX+N/x+b)_-]
=\frac{M_2-J_2^{\rm sc}(-b-t)}{2t},
$$
where $J_2^{\rm sc}$ is the moment in the scaled nuisance units. The upper envelope $M$ for $M_2$ integrates the equalized square moment at negative shifts and the concentrated square moment at positive shifts. For the mixed moment this yields the upper bound $E=(M-J^{\rm sc}_{2,\mathrm{single}}(-b-t))/(2t)$, using the concentrated lower bound at the negative shift $-b-t$. The verifier uses
$$
F-F_{\rm aff}\le
\frac{F_{\rm aff}M+2C_0E+E^2-(p/12)(b-2/t)^2}{H_0-M}
$$
where $H_0-M>0$. Integrals of positive-part powers for one or four equal coefficients are rational polynomials on their respective pieces. On $0.1\le t\le50$, the replay covers $0\le b\le2$ and $-1/2\le\beta\le0$. For larger $b$ the prediction is affine. It also records the refined efficiency table used in Section 3.

If $\beta\le-1/2$, the active own interval is at most that at $\beta=-1/2$. Write $U=\max_j u_j$. The nuisance density is bounded by $1/U$. By symmetry its conditional activation probability minus $1/2$ at $X\ge1/2$ is bounded above by $\min(1/2,(X-1/2)/U)$. Cauchy–Schwarz bounds gain by $\mathbb E[X^2\mathbf1_{\rm active}]$. Integrating the activation bound against $X^2-(1-X)^2$ gives $F\le1/6+1/(12U)$ when $U\ge1$ and $F\le7/24-U^2/24$ when $U\le1$. In either case $F\le F_{\rm aff}$ since $U^2\ge(1-p)/(4p)$ and $8p^2-5p+1>0$. These bounds also give a gap strictly larger than $188/10^6$ by splitting off $p\le0.1$, where $U\ge1.5$.

For $t\le0.1$ and nonnegative score mean, every nonaffine score has scaled intercept $b\le2$. Its positive part has mean at most $2.35$, variance at least $1/12$ by the odd component under centered reflection, and covariance with $X$ at most $t/12$ by integration by parts. Hence its gain is below $1/4-188/10^6$. For $t\ge50$ the simple bound $F\le1/3$ suffices for the proportional gain cap; the final entry of the refined efficiency table follows directly from the tail formula. To see the latter, $x\le0.02$, the equalized negative-square moment at zero is $124x^3/2520$, and the nuisance variance is at most $0.02^2/3$. For $\beta\ge0$ the moment only decreases. If $c=-\beta\in[0,1/2]$, then $M_2\le c^3/3+c\,\operatorname{Var}(N)+124x^3/2520$. For $c\ge0.02$ this gives an affine deficit larger than the clipping correction. For $c\le0.02$ it bounds the excess gain by less than $75/10^6$.

### A five-nuisance envelope for one-excess circuits

A dense row with at most five independent uniform nuisances has gain excess \(\Delta<185/10^6\) above \(1/4+p/12\). For the proof use the same scaling \(t=2/\sqrt{\sum u_j^2}\), so the normalized nuisance variance is \(1/3\). The equally spread coefficients are now \(g=2/\sqrt5\), with support radius \(R=5g/2\). At a nonpositive nuisance shift \(-b\), the integrated squared tail of this equalized sum is
\[
\frac{\displaystyle\sum_{j=0}^{2}(-1)^j\binom{5}{j}
\int_0^1((5/2-j)g-b-ty)_+^7\,dy}{2520g^5}\qquad(b\ge0).
\]
The concentrated square-moment bound on positive shifts and the lower bound on the endpoint term are unchanged. Substituting this equalized integral in the row gain calculation gives an outward interval certificate for \(1/10\le t\le50\) with \(0\le b\le R\) or \(-1/2\le\beta\le0\). If \(b\ge R\), the row is affine.

For \(\beta\le-1/2\), the activation-probability comparison above again gives \(F\le1/6+1/(12U)\) for \(U=\max_j u_j\ge1\) and \(F\le7/24-U^2/24\) for \(U\le1\). The first is at most \(1/4\). In the second use \(U^2\ge(1-p)/(5p)\) and \(10p^2-6p+1>0\) to get \(F\le1/4+p/12\).

For \(t<1/10\), consider \(\beta\ge-1/2\), so the centered score has nonnegative mean. Its positive part has variance at least \(1/12\), since its odd component under simultaneous centered reflection has magnitude at least half the absolute centered score deviation. It has mean \(m\le R+1/20\), by monotonicity up to \(b=R\), and covariance with the target at most \(t/12\) by integration by parts on the own uniform. Consequently \((m/2+t/12)^2\le(m^2+1/12)/4\) by the checked inequality \((R+1/20)/120+1/14400<1/48\), so \(F\le1/4\). For \(t>50\), use \(F\le1/3\) and \((1-p)/12=1/[3(t^2+4)]<185/10^6\).

~~~text
node NeuralNetworkResearch/MAIS-O4/verify_dense_pentagon_cap.cjs --five-nuisance-envelope
~~~

The replay certifies all 29,354 interval cells of the gain comparison and checks the small- and large-\(t\) constants.

## 2. Compact pentagonal spectrum and bias domains

Let $\tau=\sum a_i/2$ be the common scale and $l_i=a_i/\tau$, so $\sum_i l_i=2$. The two normalized frame eigenvalues are $1\pm\rho$. If $t_i=\cos 2(\theta_i-\phi)$ for a principal angle $\phi$, then $p_i=l_i/(1+\rho t_i)$. With $D=2-\sum p_i$, the proportional row upper bound and the four-line trial give
$$
D<0.00225,\qquad
D(1-\rho^2)=\rho^2\sum_i\frac{l_i(1-t_i^2)}{1+\rho t_i}.
$$
For the identity expand $p_i$ and use $\sum_i l_i t_i=2\rho$. At most one doubled pentagon direction is strictly within $\pi/10$ of the spectral axes modulo $\pi$. Each $l_i\le1+\rho$, so $D\ge \rho^2\sin^2(\pi/10)/(1+\rho)^2$ and $\rho<0.182$.

For tight weights the only vertices of the nonnegative weight polygon have three nonzero entries. The doubled directions admit only the cyclic gap pattern $(1,2,2)$ for these triples. Solving the two tightness equations gives the three weights $(2/\sqrt5,1-1/\sqrt5,1-1/\sqrt5)$. The magnitude of the second Fourier harmonic at these vertices is $\sqrt5-1$. For an anisotropic tuple, first remove its first harmonic and then add $4\rho/5$ to each entry and divide all entries by $1+2\rho$. The result is tight and nonnegative, since the removed harmonic has entrywise magnitude at most $4\rho/5$. Thus the original second harmonic is at most $(\sqrt5-1)(1+2\rho)$ in magnitude. It follows that $\sum l_i(1-t_i^2)\ge1-(\sqrt5-1)(1+2\rho)/2$. Applying the deficiency identity on $[0.1,0.182]$ excludes that interval, so $\rho<0.1$.

The third-largest efficiency is below $0.608$. Indeed for any triple $A$ let $B_k=\sum_{i\in A}e^{2k\mathrm i\theta_i}$. If the three efficiencies are at least $p_0$, remove $p_0(1+\rho t_i)$ from each of the corresponding lengths. The remaining nonnegative weights have mass $2-p_0(3+\rho\operatorname{Re}(B_1e^{-2\mathrm i\phi}))$. Their first harmonic has magnitude bounded by this mass. The first harmonic removed is $p_0[B_1+\rho(3e^{2\mathrm i\phi}+B_2e^{-2\mathrm i\phi})/2]$. The triangle inequality yields
$$
p_0(3+|B_1|)
\le 2+\rho(2-3p_0/2+p_0|B_1|+p_0|B_2|/2).
$$
The two possible ordered pairs $(|B_1|,|B_2|)$ are $((\sqrt5-1)/2,(\sqrt5+1)/2)$ and its reversal. Both contradict the inequality at $p_0=0.608$ and $\rho\le0.1$.

The maximum total independent gain improvement is $0.00046$. Thus an actual competitive row gain must be at least $F_{\rm aff}-0.000188$. With the row envelope, the replay then bounds $J_2(-\beta)/2<0.0027$ by using equalization for nonpositive arguments and concentration for positive arguments. The large-$t$ analytic bound above excludes $c\ge0.07$ in the negative centered-intercept case at this gain threshold, splitting the coefficient estimate at $c=0.15$. For smaller $c$ the variance bound gives $J_2/2\le(c^2+\operatorname{Var}(N))/2<0.0027$. The small-$t$ case either is affine or misses the gain threshold.

At a fixed-Gram optimizing bias, the usual clipping equation gives $|e_i|/(a_i+1)\le J_2(-\beta)/2$. Extending the own integral past its upper endpoint gives this inequality even outside the shallow chamber. At an optimal common scale,
$$
\tau(1+\rho^2)-1=\frac3\tau\sum_{i,j}T_{ij}G_{ij},
$$
where $T_{ij}$ is the saving derivative at fixed centered bias. Since $|T_{ij}|\le |e_i|$, Cauchy–Schwarz bounds the right side above by $3(0.0027)(3.179)(1.484\tau+2.237)$. Here $\|l\|_2\le\sqrt{2(1+\rho)}$ and the vector of absolute row sums of the normalized Gram has norm at most $\sqrt{10(1+\rho^2)}$. Hence $\tau<1.10$. All centered score means $1/2+e_i$ are positive, so the saving derivative along common scaling is nonnegative: on inactive inputs the linear centered score is strictly negative. Thus also $\tau\ge1/(1+\rho^2)>100/101$.

In this compact domain $\sum_{j\ne i}g_{ij}^2\le a_i(1.21-a_i)$. The inequality $2\sqrt{a_i(1.21-a_i)}<a_i+0.988$ gives exact shallow own integration at every competitive optimum. If $a_i\le0.1$ the stronger bound $a_i+\sum g_{ij}<0.988$ means the entire row is affine. In particular $l_i\le0.09$ implies an affine row.

## 3. Certified exclusion near the tight polygon

The Fourier representation is
$$
l_i=\frac25\left(1+\operatorname{Re}(Z_1 e^{-2\mathrm i\theta_i})+\operatorname{Re}(Z_2e^{-4\mathrm i\theta_i})\right),
\qquad |Z_1|=2\rho.
$$
Rotate and reflect the pentagon to put $Z_2$ in the sector $0\le\arg Z_2\le\pi/5$. For a box in these variables, the deficiency is enclosed through the nonnegative identity
$$
D=\sum_i\frac{l_i(-\operatorname{Re}Z_1\sin2\theta_i+\operatorname{Im}Z_1\cos2\theta_i)^2}
 {4(1+\rho\cos 2(\theta_i-\phi))(1-\rho^2)} .
$$
A competitive model needs $\sum_i\Delta_i-D/12>272/10^6$. The row envelopes ignore the excess of tied over independently optimized amplitudes, so this necessary inequality can be certified false without profiling the common scale.

All normalized efficiencies are below $0.93$, since the smallest pentagonal correlation has square $(3-\sqrt5)/8$ and $l_i\le1.1$. The verifier checks that negative $\beta$ cannot yield excess gain on this efficiency range. For nonnegative $\beta$, it evaluates the extended negative-square term $M=J_3(-\beta)/3$ with the actual four-dimensional nuisance bounds; the mixed moment is at most $M/2$. Moment bounds respect the total squared off-coefficient sum by clipping the four squared coefficients to a common level within their individual intervals. This least-majorizing vector has total at least the actual squared sum, so the cubic-moment comparison gives a valid upper bound.

For cells requiring sharper bounds, let $z_j=u_j^2$ and $\sigma=\beta-\sum_jz_j/2$. At fixed $\sigma$ one has
$$
\frac{\partial M}{\partial z_j}
=\tfrac12\left(\mathbb E[Y_j(1-Y_j)D_+]-\mathbb E[D_+^2]\right),
\qquad D_+=(-\beta-N)_+ .
$$
Integration by parts in the centered partner gives the first term and differentiation of the affine-optimal intercept gives the second term. This gives an interval mean-value envelope of the gain excess from a shape midpoint. The verifier allocates row bounds whose sum is strictly below the required gain, and checks each proposed bound independently of its numerical proposal.

The tight-frame cover exhausts the sector with $Z_1=0$ in 767 cells. A Cartesian near-tight cover exhausts the sector for $\rho\le0.001$ in 959 cells. To enlarge the radius, let $\rho_0=0.005$ and use the tight retraction from Section 2. The scaled harmonic $Z_2/(1+2\rho_0)$ belongs to the tight sector triangle, whose vertices are $0$, $\sqrt5-1$ and $\exp(\mathrm i\pi/5)$. Parametrize it by a radial factor and the fraction along the edge between the two nonzero vertices. In length coordinates those edge endpoints are
$$
\left(2/\sqrt5,0,1-1/\sqrt5,1-1/\sqrt5,0\right)
\quad\text{and}\quad
\left(2(1+h)/5,2(1-\ell)/5,2(1-\ell)/5,2(1+h)/5,0\right),
\qquad \ell=\cos(2\pi/5).
$$
Their common zero makes the lowest boundary weight independent of the fraction along the edge. Recover the actual lengths by multiplying the tight lengths by $1+2\rho_0$, subtracting $4\rho_0/5$ and restoring the bounded first harmonic. This barycentric cover exhausts $\rho\le0.005$ in 2,943 cells. Consequently a competitive model with five stored columns must have $0.005<\rho<0.1$. The dense jump comparison remains unresolved on that region.

## 4. Replay

~~~text
node NeuralNetworkResearch/MAIS-O4/verify_dense_pentagon_cap.cjs
node NeuralNetworkResearch/MAIS-O4/verify_dense_pentagon_cap.cjs --tight 4000
node NeuralNetworkResearch/MAIS-O4/verify_dense_pentagon_cap.cjs --tube 4000
node NeuralNetworkResearch/MAIS-O4/verify_dense_pentagon_cap.cjs --tube-barycentric 4000
~~~

The first command checks the universal gain, bias and compact constants. The other commands check their entire stated shape sectors. The bounded preview modes report residual boxes in the remaining anisotropic region.

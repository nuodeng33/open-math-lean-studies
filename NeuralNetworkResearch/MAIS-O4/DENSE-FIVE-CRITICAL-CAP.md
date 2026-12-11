# The five-feature critical cap exceeds the regular pentagon cap near the dense limit

Let \(h=\cos(\pi/5)\). For the planar tied ReLU problem, \(c^*(m,2,S)>h+10^{-11}\) for every \(m\ge5\) and \(0\le S\le10^{-25}\). At \(S=0\), every four-feature optimizer at caps in \([h,h+10^{-11}]\) admits a strict loss decrease by adding a fifth column to its mean-bias padding. The geometric and variational reductions are analytic. The moment-ratio monotonicities use exact polynomial sign checks, and the final two-coordinate exclusion uses outward interval arithmetic.

The inherited premises are the [dense no-five theorem at \(h\)](DENSE-PENTAGON-FOURIER-LOCALIZATION.md), the [strict square trial and all-cap bound on three stored columns](DENSE-FOUR-LINE-CAP.md), and the [universal dense row and bias envelopes](DENSE-PENTAGON-CAP.md). The latter apply to three partner inputs by appending one zero coefficient.

## 1. Padding stability and the compact domain

Fix any optimizer of the dense capped four-feature value \(P_{4,2,0}(h)\). It has four nonzero columns since at most three stored columns lose to the square trial. Both common positive Gram scaling and arbitrary bias variations preserve its cap, so the optimizer is stationary for those variations. These are the only first-order stationarity conditions used below. Suppose adding a fifth column with its mean bias at zero length has no strictly decreasing quadratic direction. The following bounds rule that out. Throughout the dense calculation \(v=1/12\).

Write \(G_{ij}=w_i\cdot w_j\), \(F=\sum_iw_iw_i^\top\), and \(a_i=\|w_i\|^2\). Let \(Z_i=m_i+\sum_jG_{ij}(X_j-1/2)\), with \(m_i=1/2+e_i\). The old row loss is its affine squared loss minus
\[
C_i=\mathbb E[(Z_i)_-^2+2X_i(Z_i)_-],
\]
which is convex in the bias. Adding a fifth column \(z\) and holding the centered old biases fixed shifts each old score by independent centered noise \((w_i\cdot z)(X_5-1/2)\). Jensen's inequality bounds each old-row increase by \(v(w_i\cdot z)^2\). The new row is uniformly affine for small \(z\) with its score mean held at \(1/2\), so its change from the dropped loss is \(v[-2\|z\|^2+\sum_i(w_i\cdot z)^2+\|z\|^4]\). A direction with \(\lambda_{\min}(F)<1\) strictly decreases the loss, so \(F\succeq I\). The Lean file proves the clipping identity and convexity and formalizes the integral Jensen step as `MAIS.integral_clipped_loss_le_of_affine_control` under the mean-preserving affine-risk bound. [Lean source](../Formal/MAISClipping.lean#L70)

Let the frame eigenvalues be \(\tau(1\pm\rho)\), set \(T_i=(G^2)_{ii}/a_i\), \(p_i=a_i/T_i\), and \(D=2-\sum_i p_i\). Then \(D\ge0\) by Cauchy–Schwarz against the projection leverages \(w_i^\top F^{-1}w_i\), which sum to two. Write \(\Delta_i\) for the actual row gain above the affine independent-amplitude gain \(1/4+p_i/12\), and \(\Gamma=272/10^6\). The square trial gives \(L_4<1/6-\Gamma\), hence \(\sum_i\Delta_i>\Gamma+D/12\). Since the inherited upper bounds are \(\Delta_i\le\min(0.00018,0.00023p_i)\), each actual row satisfies \(\Delta_i>-0.000188\).

The inherited bias envelope at this gain threshold gives \(J_2(-\beta_i)/2<0.0027\), where \(\beta_i=m_i/a_i-1/2\) and \(J_2\) is the second negative-part moment of the normalized partner offset. It implies \(|e_i|<0.0027(a_i+1)\). Indeed the free bias equation is \(e_i=-\mathbb E[(X_i-Z_i)\mathbf1_{Z_i<0}]\). Conditional on a negative partner offset \(-d\), the right-side magnitude integrates \(d+(1-a_i)x\) up to \(\min(1,d/a_i)\). Extending the nonnegative integrand to \(d/a_i\) gives an upper bound \((a_i+1)d^2/(2a_i^2)\), even before shallow clipping has been justified.

Common-scale stationarity at fixed centered biases gives
\[
\sum_i C'_i=2v(\operatorname{tr}F^2-\operatorname{tr}F)
=4v\tau[\tau(1+\rho^2)-1].
\]
Here \(C'_i=\sum_jG_{ij}C_{ij}\), where \(C_{ij}=-2\mathbb E[(X_i-Z_i)\mathbf1_{Z_i<0}(X_j-1/2)]\) and \(|C_{ij}|\le|e_i|\). Use \(\|\,|G|\mathbf1\|_2\le2\|G\|_F\) and \(\|a+\mathbf1\|_2\le\tau\sqrt{2(1+\rho)}+2\). It follows that
\[
\tau-1\le0.0081\sqrt{8(1+\rho^2)}[\tau\sqrt{2(1+\rho)}+2].
\]
First \(\rho\le1\) gives \(\tau<1.139\). Since \(F\succeq I\), \(\rho\le(\tau-1)/\tau<0.123\). Using \(\sqrt{8(1+\rho^2)}<2.85\) and \(\sqrt{2(1+\rho)}<1.5\) gives \(\tau<1.085\) and \(\lambda_{\max}(F)\le 2\tau-1<1.17\).

All rows clip only below the top of their own uniform support. In fact \(\sum_{j\ne i}|G_{ij}|\le\sqrt{3a_i(1.17-a_i)}<0.9946(a_i+1)\), by maximizing the ratio over \(a_i\in[0,1.17]\). The maximum raw negative partner offset \((a_i+\sum_{j\ne i}|G_{ij}|-1)/2-e_i\) is therefore less than \(a_i\). If \(a_i\le0.21\), the stronger \(a_i+\sqrt{3a_i(1.17-a_i)}+0.0054(a_i+1)<1\) instead shows that the whole row is affine.

## 2. The moment ratio forced by stationarity

On one row, reflect each partner variable with a negative coefficient, and write \(a=a_i\), \(p=a/T\), \(m=1/2+e\), \(u_j=|G_{ij}|/a\), \(\beta=m/a-1/2\), and \(j_k=\mathbb E[(-\beta-\sum_j u_j(Y_j-1/2))_+^k]\). The shallow own integral gives
\[
\begin{aligned}
\textstyle\sum_j u_j^2&=(1-p)/p,\qquad m=1/2-(a+1)j_2/2,\\
C&=a(a+1)j_3/3,\qquad
\Delta=C-p(T-1)^2/12-e^2,\\
a(1-H)&=(a+1)j_1,\qquad
C'=(2a+1)a j_3/3+(a+1)m j_2.
\end{aligned}
\]
Here \(H\) is half the raw bias second derivative. For the scale derivative, a raw negative offset \(d\) changes to \(t d+(t-1)m\) under Gram scaling, with clipping saving \((ta+1)\mathbb E[(t d+(t-1)m)_+^3]/(3t^2a^2)\). For the actual gain identity, the affine loss excess over the affine independent-amplitude optimum is \(p(T-1)^2/12+e^2\).

The shallow formula now justifies the old-row quadratic change \(vH_i(w_i\cdot z)^2\) under adding the centered fifth column. Thus padding stability requires \(F-I\succeq\tfrac12\sum_i(1-H_i)w_iw_i^\top\). Multiply by \(F\), take traces, and use common-scale stationarity. The result is \(\sum_i C'_i\ge v\sum_i(1-H_i)(G^2)_{ii}\). Some row clips because otherwise the loss is at least the affine rank floor \(1/6\), and every unclipped row has zero \(j_1\) and scale derivative. At least one clipped row must therefore satisfy
\[
\boxed{\quad m\,j_2/j_1+\frac{a(2a+1)}{3(a+1)}j_3/j_1\ \ge T/12 .\quad}
\]

## 3. Geometry and the four-variable reduction

Align the first coordinate with the tested row and write \(F=\left(\begin{smallmatrix}T&V\\V&U\end{smallmatrix}\right)\). Its three off-input columns have projective offsets \(\theta_j\in(-\pi/2,\pi/2]\). Sort the values \(x_j=a_j\cos^2\theta_j\) so \(x_1\ge x_2\ge x_3\), with sum \(T-a\). For finite slopes, \(\sum x_j\tan\theta_j=V\) and \(\sum x_j\tan^2\theta_j=U\). Two of the three slopes have the same sign. They have magnitudes at least \(b=\tan(\pi/5)\) and \(B=\tan(2\pi/5)\), and all three cannot have the same sign because the third angular distance would be at least \(3\pi/5>\pi/2\).

Put \(Z=b^2x_2+B^2x_3\) and \(C_0=bx_2+Bx_3\). The same-side pair and the balance equation give \(U\ge Z+(C_0-|V|)_+^2/x_1\). The displayed assignment minimizes the lower bound over the unknown signs and order: put the smaller same-side weight at the larger slope, then exchange any heavier same-side weight with the opposite-side one to decrease both weighted terms and increase the denominator. If a partner is perpendicular, \(x_3=0\) and it contributes zero to \(V\). The other two lie on opposite sides, and dropping the perpendicular partner's positive contribution to \(U\) yields the same inequality. Since \(F\succeq I\) and \(\operatorname{tr}F\le2.17\), a necessary row-only guard is
\[
2.17-T\ge Z+\frac{(C_0-\sqrt{(T-1)(1.17-T)})_+^2}{x_1}.
\]

For a quantitative anisotropy loss put \(\gamma=2C_0/x_1\), \(G_0=Z+C_0^2/x_1-T\), \(A=\sin(\pi/5)\sqrt{T-a}\), and \(B_0=\sqrt{2.17-a}\). The angular bound gives \(U-T+\gamma|V|\ge G_0\). Exactly
\[
D=(\det F)^{-1}\sum_j a_j V_j^2/T_j,
\]
where \(V_j\) is the off-diagonal entry of \(F\) in coordinates aligned with that column. This follows from the difference between the corresponding entry of \(F^{-1}\) and \(1/T_j\). The other rows have \(V_j=(U-T)\cos\theta_j\sin\theta_j+V\cos(2\theta_j)\). By the weighted \(\ell^2(a_j)\) triangle inequality,
\[
D\ge\frac{pV^2+[(A|U-T|-B_0|V|)_+]^2/1.17}{\det F}.
\]
Since \(A(G_0)_+\le(A\gamma+B_0)|V|+(A|U-T|-B_0|V|)_+\), Cauchy–Schwarz gives a row-only lower bound
\[
D\ge D_{\rm low}:=\frac{A^2(G_0)_+^2}{(1.085)^2[(A\gamma+B_0)^2/p+1.17]}.
\]
The direct additional bound \(D\ge p[(G_0-2.17+2T)_+/\gamma]^2/(1.085)^2\) is valid when \(\gamma>0\).

Every partner also has \(p_j\ge x_3/(1.17h^2)\). At least one has \(p_j\ge x_3/(1.17\cos^2(2\pi/5))\), because at least one offset has absolute projective angle at least \(2\pi/5\).

The nuisance fraction simplex is parametrized by
\[
r_1=1-\frac{1-w}{2-s},\qquad r_2=\frac{(1-w)(1-s)}{2-s},\qquad r_3=\frac{(1-w)s}{2-s},\qquad 0\le w\le1,\quad0\le s\le1/2.
\]
Then \(x_j=(T-a)r_j\) and \(u_j^2=(1/p-1)r_j\). Since \(a>0.21\) in a clipped row and \(1\le T\le1.17\), the row check has four variables \((p,T,w,s)\) with a positive lower bound on \(p\). The scalar \(m\) is separately restricted by its bias equation.

## 4. Three-nuisance budget

The inherited moment equalization bounds give a cubic tail upper bound by making the three nuisance coefficients equal to \(\sqrt{(1/p-1)/3}\). The same equalization bounds the squared moment at a nonpositive tail shift. Concentration in one coefficient bounds it at a nonnegative shift. These are the pairwise secant comparisons in the [dense row envelope](DENSE-PENTAGON-CAP.md#1-four-nuisance-row-envelopes). The verified script starts with \(m\ge1/2-0.0027(a+1)\). A squared-moment upper bound improves this lower bound through the bias equation, since the moment decreases in \(m\). After three updates it bounds \(C\) by the equalized cubic moment at the resulting lower \(m\), subtracts \(p(T-1)^2/12\), and drops \(-e^2\).

The [row checker](verify_dense_five_critical_cap_rows.cjs) verifies 200 bins of \(p\in[0,1]\) and \(T\in[1,1.17]\) in 76,175 outward interval test cells. The largest cap is \(168696/10^9\). Numerical probes only propose caps. Bins that need no sharpening take the upstream universal proportional or absolute cap directly, and affine bins use zero. The checker imports [outward interval arithmetic](verify_four_line_global_localization.cjs) and [interval cube moments](verify_dense_pentagon_cap.cjs) from the earlier certificates.

## 5. The exclusion inequality

Let \(Q\) be the largest sum of three verified row caps allowed by the remaining total efficiency budget \(2-p-D_{\rm low}\) and the three partner floors in Section 3. At finite bin resolution, constraining bin lower endpoints by the budget gives a conservative integer maximum. Competitiveness requires
\[
\Delta>\Gamma-Q+D_{\rm low}/12.
\]
The rest of the proof rules out a clipped row that satisfies both this gain requirement and the boxed moment ratio from Section 2. The nuisance elimination reduces the certified search to two coordinates.

## 6. Exact nuisance elimination on \(\beta\ge u_3/2\)

Order the nuisance magnitudes \(u_1\ge u_2\ge c_0=u_3\). Fix \(\beta\ge c_0/2\) and the sum of squares. The ratios \(j_2/j_1\) and \(j_3/j_2\) are nondecreasing when the two largest squared magnitudes are equalized with \(c_0\) held fixed. After those two magnitudes are equal, both ratios are also nondecreasing as \(c_0\) increases at fixed total variance while it stays the smallest magnitude and the same condition on \(\beta\) holds.

For the first claim put \(A=(u_1+u_2)/2\), \(B=(u_1-u_2)/2\), \(d=A+c_0/2-\beta\), and \(\ell=B+c_0/2-\beta\). Write \(P_n(z)=z_+^n-(z-c_0)_+^n\). The cube moment formula simplifies, because \(\beta\ge c_0/2\), to
\[
j_k=\frac{P_{k+3}(d)-P_{k+3}(\ell)}
{(k+1)(k+2)(k+3)u_1u_2c_0}.
\]
Zero coefficients are treated by continuity. For \(n=4,5\) the corresponding moment ratio is \(k+1\) over \(k+4\) times
\[
R_n(d,\ell)=\frac{P_{n+1}(d)-P_{n+1}(\ell)}{P_n(d)-P_n(\ell)},
\qquad n=k+3.
\]
The secant \(R_n\) is nondecreasing in each endpoint because it averages \(P_{n+1}'(z)/P_n'(z)\) against \(P_n'(z)\). That quotient increases in \(z\) because it is a constant times the mean of \(x\) on \([(z-c_0)_+,z]\) with weight \(x^{n-2}\). For \(\ell\le0\), the ratio is independent of \(\ell\) and increasing \(A\) raises it directly. For \(\ell>0\), \(d-\ell=u_2\ge c_0\). Increasing \(A\) at fixed \(A^2+B^2\) has \(dB/dA=-A/B\), and \(A/B\le d/\ell\) since \(\beta\ge c_0/2\). It suffices to show \(\ell\,\partial_d R_n-d\,\partial_\ell R_n\ge0\), with \(c_0\) held fixed in both partial derivatives.

After homogenizing to \(d=1\), put \(x=\ell/d,\ y=c_0/d\), where \(x,y\ge0,\ x+y\le1\). With \(D_n=P_n(1)-P_n(x)\) and \(E_n=xP_n'(1)+P_n'(x)\) in this normalization, the sign polynomial is \(E_{n+1}D_n-E_nD_{n+1}\). On \(x\ge y\), divide by the nonnegative factor \(y^2(1-x)^3\) and write \((x,y)=(s+t/2,t/2)\). On \(x\le y\), divide by \(x\) and use \((x,y)=(t/2,s+t/2)\). In either case \(s,t\ge0,\ s+t\le1\). Homogenizing on \(s+t+u=1\) gives only nonnegative coefficients in all four cases. The degrees are \(4,8\) for \(n=4\) and \(6,10\) for \(n=5\), respectively. The ratio inequalities extend to the chamber boundaries by continuity where the moments are nonzero.

For the second claim let the two equal coefficients be \(a_0=\sqrt{(\lambda-c_0^2)/2}\), \(\lambda=\sum_j u_j^2\). Now \(B=0\) and \(\ell\le0\), so the secant depends on \(d=a_0+c_0/2-\beta\) and \(l=(d-c_0)_+\). If \(l=0\), the ratio just increases with \(d\). Otherwise \(a_0\ge d>c_0\). The relative rate of decrease of the lower endpoint and increase of the upper one is \((a_0+c_0)/(a_0-c_0)\le(d+c_0)/(d-c_0)\). Put \(x=l/d\) and \(f_n(x)=(1-x^{n+1})/(1-x^n)\). The sufficient derivative inequality is \(x f_n(x)\ge (x^2-x+2)f_n'(x)\). After clearing the positive denominator, the two sign polynomials are
\[
\begin{aligned}
n=4:\quad&x(1-x)^4(x^4+2x^3+2x^2+4x+1),\\
n=5:\quad&x(1-x)^3(2x^4-x^7-x^6+6x^2+3x+1).
\end{aligned}
\]
Both are nonnegative on \([0,1]\), using \(x^7+x^6\le2x^4\). The proof also shows that \(j_3/j_1\), the product of the two consecutive ratios, has the same monotonicity.

For fixed nuisance coefficients, the ratios are nonincreasing in \(\beta\). The density of the centered sum of independent uniforms is log-concave. For \(z>0\), the density proportional to \(z^k f(z+\beta)\) is the size-biased law whose mean is \(j_{k+1}/j_k\). Increasing \(\beta\) stochastically decreases this law by the monotone likelihood ratio of a shift of a log-concave density. The argument includes zero coefficients by continuity.

These facts give a nuisance-free curvature envelope on parameter boxes where the lower bound on \(\beta\) exceeds half the largest admissible \(c_0\). For fixed \(p,T\), the angular guard is weakest at \(x_2=x_3\) when \(x_3\) is fixed. Inserting \(x_2=x_3\) and \(x_1=T-a-2x_3\) gives a scalar inequality with the right side increasing in \(x_3=a c_0^2\). Its largest root or endpoint bounds the admissible \(c_0\). Evaluate both ratios at this bound, with the two larger magnitudes equal and \(\beta\) at its lower bound. To preserve more of the coupling in the angular guard, retain \(x_3\) and solve the guard for the largest admissible \(x_2\) at that \(x_3\). Its right side is increasing in \(x_2\), and the first part of the lemma permits evaluation at that largest \(x_2\). Section 7 extends this reduction to the entire competitive domain.

The [exact sign checker](verify_dense_five_critical_cap_ratios.py) checks the four homogeneous polynomials and both factorizations, as well as the lower-threshold polynomials in Section 7. The four high-threshold polynomials have 14, 42, 27, and 63 nonzero homogeneous coefficients.

## 7. All competitive rows have nonnegative normalized intercepts

The lower-threshold case \(0\le\beta\le c_0/2\) also has both ratio monotonicities. For equalizing the two largest coefficients, normalize the proving polynomial by \(A=(u_1+u_2)/2\) and set \(b=B/A,\ c=c_0/A,\ t=(c_0/2-\beta)/A\). Here \(b,c,t\ge0,\ b+c\le1,\ 2t\le c\). Write
\[
d=1+t,\qquad l=b+t,\qquad q_0=t-b,\qquad
D_n=d^n-(d-c)^n-l^n+(l-c)_+^n-(q_0)_+^n.
\]
These are the successive cube polynomial numerators with both interior endpoints retained. The sign of the derivative of \(D_{n+1}/D_n\) under equalizing the pair is the sign of \(E_{n+1}D_n-E_nD_{n+1}\), with
\[
E_n=n\bigl[b(d^{n-1}-(d-c)^{n-1})+l^{n-1}-(l-c)_+^{n-1}-(q_0)_+^{n-1}\bigr].
\]
Indeed the sign test is \(B\partial_A-A\partial_B\) before normalizing, with \(c_0,\beta\) fixed. There are three cases for the signs of \(l-c\) and \(q_0\), because the case with both positive is impossible. For \((s,u,v)\) nonnegative with \(s+u+v\le1\), these cases have the following tetrahedral coordinates and positive factors to divide out:

| Case | \(b\) | \(c\) | \(t\) | Factor |
| --- | --- | --- | --- | --- |
| \(l\ge c\), \(q_0\le0\) | \(s+u/2+v/3\) | \(u/2+2v/3\) | \(v/3\) | \(c^2(1-b)^3\) |
| \(l\le c\), \(q_0\le0\) | \(s/2+v/3\) | \(s/2+u+2v/3\) | \(v/3\) | \(1\) |
| \(q_0\ge0\) | \(s/3\) | \(2s/3+u+v\) | \(s/3+v/2\) | \(b\) |

The exact homogeneous coefficients of the divided polynomials are all nonnegative. Their degrees and nonzero counts are \((4,34),(9,203),(8,161)\) for \(n=4\) and \((6,83),(11,345),(10,282)\) for \(n=5\). The formulas at the seams agree.

For increasing \(c_0\) after the two largest are equal, normalize by the common magnitude \(a_0\) and put \(c=c_0/a_0,\ t=(c_0/2-\beta)/a_0\). Use \(d=1+t,\ l=1+t-c\), \(D_n=d^n-l^n-2t^n\), and \(E_n=n[(1-c)d^{n-1}+(1+c)l^{n-1}-2t^{n-1}]\). The derivative sign polynomial is again \(E_{n+1}D_n-E_nD_{n+1}\). Dividing by \(1-c\) and substituting \(c=x+y,\ t=y/2\) gives nonnegative homogeneous coefficients on \(x,y\ge0,\ x+y\le1\). The degrees and nonzero counts are \((8,35)\) and \((10,60)\) for \(n=4,5\). The sign replay in Section 6 checks all of these coefficients.

The verifier also certifies that every competitive row has \(\beta>0\). For each \(p\)-bin, use the three other caps with total efficiency at most \(2-p\) to infer a lower bound on this row's \(\Delta\). The response subintervals of width \(1/400\) give an outward upper bound \(a\le0.9560375000000026<0.96\) on the retained rows after 11,220 interval checks. The omitted small-\(p\) bins have \(a\le0.175(1.17)<0.21\). The centered bias bound \(m\ge1/2-0.0027(a+1)\) gives \(\beta=m/a-1/2>1/100\) from \(a<0.96\).

The positive-intercept guard and the ratio lemmas permit the following reduction. For fixed \(p,T,x_3\), replace \(x_2\) by the largest value allowed by the monotone angular guard. To remove the last nuisance coordinate, bracket \(x_3\) below by the necessary moment ratio after unconstrained equalization of the larger pair, and above by the angular guard. The efficiency floors then apply at the lower endpoint of that bracket.

## 8. Reducing the remaining check to finite \((p,T)\) families

For fixed \(p,T\), use any uniform lower bound on the positive intercept \(\beta\). The unconstrained equalization of the largest pair bounds the required moment ratio above by an increasing function of \(x_3=a u_3^2\). Solving that upper ratio against \(T/12\) gives a necessary lower bound on \(x_3\), and solving the weakest angular guard at \(x_2=x_3\) gives its upper bound. Either bound can be bracketed using one-variable monotone inequalities. No root of the actual three-coefficient ratio need be found.

Within the resulting range of \(x_3\), the partner-floor contribution to the bin budget only changes when \(x_3\) crosses one of the explicit thresholds \(k(1.17)h^2/200\) and \(k(1.17)\cos^2(2\pi/5)/200\). On each closed piece use the weaker floor at its lower endpoint. A gain envelope may use the larger pair equalized and the smallest coefficient evaluated at the upper endpoint, since this move increases the equalized squared and cubic tail moments. The dropped anisotropy loss can be restored with any lower bound valid throughout the piece.

A sharper gain envelope keeps an angular upper bound \(U_2\) on \(x_2\), computed from the lower \(x_3\) endpoint using the increasing angular inequality. Write \(R=T-a\) and \(U_3\) for the upper endpoint of \(x_3\). Set
\[
x_3^*=\min(U_3,U_2,R/3),\qquad
x_2^*=\min(U_2,(R-x_3^*)/2),\qquad
x_1^*=R-x_2^*-x_3^*.
\]
Every sorted feasible vector obeys \(x_3\le x_3^*\) and \(x_2+x_3\le\min(U_2+x_3^*,(R+x_3^*)/2)=x_2^*+x_3^*\). Thus it majorizes the starred vector, whose normalized squared nuisance coefficients give upper bounds on both \(j_2\) and \(j_3\) for a nonpositive tail shift. The inherited equalization inequalities suffice for this gain comparison. The ratio lemma is needed only for the lower bound on \(x_3\).

This supplies a finite family of two-coordinate budget inequalities. The checker uses the explicit efficiency-bin thresholds in place of subdivision in nuisance shape.

## 9. Tighter two-coordinate envelopes

For ordered nuisance fractions \(r_j\), set \(f=\tfrac12\sum_j\sqrt{r_j}\), \(s=\sqrt{(1-p)/p}\). The raw normalized clipping threshold \(d=\sum_j u_j/2-\beta\) has the exact expression
\[
d=fs-(m/T)s^2+1/2-m/T.
\]
For upper \(f,T\) and lower \(m\), maximizing this concave quadratic on the \(s\) interval gives a safe upper threshold. This avoids decoupling the two terms that contain \(p\). For a prescribed upper bound on \(x_2,x_3\), the maximal \(f\) is obtained from the starred vector in Section 8 at the lowest allowed \(R=T-a\). In normalized fractions, the two upper bounds \(x_2/R,x_3/R\) decrease as \(R\) increases, and the maximum of \(\sum\sqrt{r_j}\) is attained by the least-majorizing vector in the allowed set.

At a fixed *raw* threshold \(d\), each moment ratio \(J_{k+1}/J_k\) is nonincreasing in an individual nuisance coefficient \(u\). To see this, condition on its uniform. The ratio is the weighted average of the rest-ratio at thresholds \(d-y\) on \(0\le y\le u\), with weights \(J_k^{\rm rest}(d-y)\). Log-concavity of the sum of the remaining uniforms implies its ratio increases with threshold, by the same monotone likelihood ratio argument as in Section 6. Extending the averaging interval adds only smaller values. The deterministic remainder case has ratio equal to the positive part of its threshold and obeys the same statement. Consequently one upper raw threshold and simultaneous lower nuisance coefficients suffice for both moment-ratio bounds on an interval piece. Analogous monotonicity of unnormalized moments at fixed raw threshold follows directly from the integrand.

For an \(x_3\) piece and a trial upper bound on \(x_2\), equalize the largest pair as far as that trial ceiling permits, using Section 7. Then apply the raw-threshold ratio bound above to this envelope. A ratio strictly below \(T/12\) certifies that any remaining candidate needs larger \(x_2\). The resulting lower \(x_2\) may be used in the angular loss and as an independent floor on the second partner's efficiency.

There is also a feedback from the required gain to the bias and padding constraints. If \(\Delta>\Delta_{\rm need}\), then
\[
C> C_{\rm need}:=(\Delta_{\rm need}+p(T-1)^2/12)_+
\]
when the displayed lower bound is positive. With upper bounds \(R_{32},R_{31}\) on \(j_3/j_2,j_3/j_1\), respectively,
\[
|e|\ge \frac{3 C_{\rm need}}{2aR_{32}},\qquad
\frac{a(1-H)}2\ge \frac{3 C_{\rm need}}{2aR_{31}} .
\]
The first reduces the upper \(m\) in the curvature inequality and deducts a positive \(e^2\) in the upper gain. The second tightens the angular constraint: the rank-one padding inequality on this row gives \(|V|^2\le (T-1-a(1-H)/2)(U-1)\). Thus a proof of a positive budget requirement also tightens the upper feasible \(x_2\).

The [two-coordinate verifier](verify_dense_five_critical_cap.cjs) implements these contractions. It reports separate margins from the row budget, curvature and gain checks.

## 10. Aggregate trace tightening

The verified actual-row envelope \(\overline\Delta(p,T)\) also gives a global trace bound before any angular ratio check. Let \(\lambda\ge0\). Since \(\sum_i p_i\le2\), \(\sum_i\Delta_i>\Gamma\), and \(a_i=p_iT_i\),
\[
\operatorname{tr}F
\le 2+\sum_i[p_i(T_i-1)+\lambda\overline\Delta(p_i,T_i)]-\lambda\Gamma .
\]
For each efficiency bin, bound the summand on the response cells of width \(1/400\), using the already verified independent cap and two-variable gain bound. Response cells that cannot meet the row competitiveness budget may be discarded. A finite integer maximum over four efficiency bins then bounds the trace using the total budget of two on their lower endpoints. The computation for \(\lambda=250\) gives the outward bound \(2.1062161450002272<2.107\). Thus one may use \(\operatorname{tr}F<2.107\), \(\lambda_{\max}(F)<1.107\), and \(\det F<(1.0535)^2\) in the shape guards and floors. This argument only tightens the original \(1.17\) domain and does not assume any of the final row ratio inequalities.

The [row checker](verify_dense_five_critical_cap_rows.cjs) verifies the trace bound on 13,600 response cells, retaining 5,086 for the integer budget.

## 11. Complete exact replay and the critical cap

From the repository root, run:

~~~text
python -B NeuralNetworkResearch/MAIS-O4/verify_dense_five_critical_cap_ratios.py
node NeuralNetworkResearch/MAIS-O4/verify_dense_five_critical_cap.cjs
~~~

The Python script uses SymPy for exact polynomial identities and nonnegative coefficient checks. The Node verifier regenerates the 200 row caps, proves the positive-intercept and trace guards, and checks the final \((p,T)\) cover. The cover starts at \(p=35/200\), below the clipped-row lower bound \(0.21/1.107\). It ends at \(p=1\) and includes the full response range \(1\le T\le1.107\), shortened individually by the necessary gain budget. Each retained box is rejected by the row budget, geometric infeasibility, or a strict curvature or gain comparison over every surviving efficiency-floor piece. The complete replay checks 4,156 response boxes and 45,900 pieces, leaving zero open boxes.

The certificate contradicts the boxed condition on a clipped row under padding stability. Thus every dense optimizer of \(P_{4,2,0}(h)\) can strictly improve when padded with a small fifth column in a suitable direction. Since the dense capped five-feature value at \(h\) is \(P_{4,2,0}(h)+1/12\), the resulting five-column witness beats \(P_{5,2,0}(h)\) with the cap removed. Keeping a fixed such witness, continuity of its loss and of the capped value on a common compact parameter domain preserves the strict gap for all sufficiently small positive \(S\). Compact attainment then implies \(c^*(5,2,S)>h\). [Dense no-five theorem](DENSE-PENTAGON-FOURIER-LOCALIZATION.md#4-consequences-of-the-full-dense-exclusion) · [Compactness and continuity](ATTAINMENT-AND-PLANAR-JUMPS.md)

For every \(m\ge5\), projective packing permits at most five nonzero columns at \(h\). Therefore \(P_{m,2,S}(h)=P_{5,2,S}(h)+(m-5)v(S)\), where \(v(S)=(1-S)/3-(1-S)^2/4\). The improving five-column witness pads with the same \(m-5\) mean-bias rows, so the strict inequality and the interval of sparsities transfer to every \(m\ge5\).

### First sparsity with equality to the unrestricted loss at the pentagon cap

For five features, let \(D_h(S)=P_{5,2,S}(h)-P_{5,2,S}(1)\). This function is continuous on \([0,1]\) by compact attainment on a common parameter domain. It is semialgebraic over the real algebraic numbers by the [planar frontier construction](PLANAR-STATIONARY-FRONTIER.md). The dense proof gives \(D_h(0)>0\). The [high-sparsity pentagon plateau](GLOBAL-PENTAGON-PLATEAU.md) gives \(D_h(S)=0\) for sufficiently large \(S<1\). Thus
\[
\sigma_h=\min\{S\in[0,1]:D_h(S)=0\}
\]
is an interior algebraic number. It is the right endpoint of the initial interval on which \(c^*(5,2,S)>h\), and \(c^*(5,2,\sigma_h)\le h\) by attainment at \(h\). The same initial interval gives the strict lower bound for every \(m\ge5\) by the padding comparison.

### Explicit positive-sparsity interval

The quantitative replay uses \(\eta=10^{-10}\) and \(h_+=h+10^{-11}\). Fix a cap \(c\in[h,h_+]\) and a dense optimizer \(W\) of \(P_{4,2,0}(c)\). The square trial is feasible at every such cap, so the same gain budget and stationarity conditions apply. In the angular comparisons of Section 3, replace \(\pi/5\) by \(\arccos h_+\). Each pair of same-side neighbors still has one angle at least \(\arccos h_+\) and the other at least \(2\arccos h_+\), and three neighbors cannot lie on a single side. The [right-cap no-five bound](DENSE-PENTAGON-FOURIER-LOCALIZATION.md#rounding-the-cap-to-the-regular-pentagon-cap) gives \(P_{5,2,0}(c)=P_{4,2,0}(c)+v\) throughout this range.

Give the fifth row its mean bias at zero length. Let \(F=\sum_{i=1}^4 w_iw_i^\top\), \(v=1/12\), and put \(t^2=\eta/12\). On adding \(z=t\xi\), \(\|\xi\|=1\), keep the old centered biases fixed and the new score mean equal to \(1/2\). The initial common-scale bound gives \(\operatorname{tr}F<2.278\) before assuming padding stability. Thus the new row is uniformly affine for \(t\le.002\), with loss change \(v[-2t^2+z^\top Fz+t^4]\).

If \(\lambda_{\min}(F)<1-\eta\), choose its unit eigenvector for \(\xi\). The Jensen bound of Section 1 and the new-row formula give a total change at most \(-\eta t^2/6+v t^4\le-\eta^2/144\).

Now let \(F\succeq(1-\eta)I\). From the trace estimate with \(\rho\le(\tau-1+\eta)/\tau\) we get \(\rho<.123\) and \(\tau<1.084\), hence \(\lambda_{\max}(F)<1.17\). In particular the shallow clipping formulas apply. Write \(M_{\mathrm{pad}}=F+\sum_iH_iw_iw_i^\top\), so the quadratic loss change at padding is \(v z^\top(M_{\mathrm{pad}}-2I)z\).

To rule out \(M_{\mathrm{pad}}\succeq 2(1-\eta)I\), multiply \(F-(1-\eta)I\succeq\tfrac12\sum_i(1-H_i)w_iw_i^\top\) by \(F\), take traces, and use scale stationarity. With \(R_i\) the left side of the boxed moment condition in Section 2 and \(\omega_i=a_i(1-H_i)=(a_i+1)j_1\), this gives
\[
\sum_i\omega_i(T_i/12-R_i)\le2v\eta\,\operatorname{tr}F.
\]
For each row, \(j_3\le j_1\) because the own-input clipping threshold is below one. Thus \(C_i=a_i(a_i+1)j_3/3\le1.17\,\omega_i/3\). The square trial gives \(\sum_iC_i>\Gamma\) and hence \(\sum_i\omega_i>3\Gamma/1.17\). Since \(2v\cdot2.278\cdot1.17/(3\Gamma)<600\), some clipped row must satisfy \(R_i\ge T_i/12-600\eta\).

The quantitative replay handles this relaxed condition and \(T\ge1-\eta\). It proves \(a_i\le.96\) for every competitive old row, and excludes the necessary moment condition under the approximate padding stability bounds. It follows that \(\lambda_{\min}(M_{\mathrm{pad}})<2(1-\eta)\). Use the corresponding unit eigenvector for \(\xi\).

For the perturbation, the shallow own-input formula continues to hold. The ratio \(\sum_{j\ne i}|G_{ij}|/(a_i+1)\) is at most \(\sqrt{3a_i(1.17-a_i)}/(a_i+1)\), whose maximum is \(\sqrt3\cdot1.17/(2\sqrt{2.17})<.70\). The intercept has a margin above \(-a_i\) of at least \((.15-.0027)(a_i+1)>t\sqrt{a_i}/2\). If all old off magnitudes in row \(i\) are below \(.009\), its minimum score before perturbation is at least \(.02-.0027(1.96)-3(.009)/2>.001\). Since \(t\le.002\), this row stays affine.

Otherwise choose a partner with old off magnitude \(k\ge.009\). Conditioning on the remaining partners gives a density bound \(1/k\) for the intercept \(B\). The function \(J(s)=\mathbb E[(-B-s)_+^3]\) has third derivative \(-6\Pr(B+s<0)\), which is \(6/k\)-Lipschitz. Its Taylor remainder beyond third order is at most \(|s|^4/(4k)\). For the new centered uniform input the first and third moments vanish and the fourth moment is \(1/80\). Multiplying by the shallow clipping coefficient \((a_i+1)/(3a_i^2)\) bounds each old-row remainder in magnitude by
\[
\frac{a_i+1}{3a_i^2}\frac{|w_i\cdot z|^4}{4k\cdot80}
\le\frac{a_i+1}{960k}t^4 .
\]
The four old-row remainders and the new-row term \(v t^4\) are at most \(t^4\), since \(4(1.96)/(960\cdot.009)+1/12<1\). Hence the improved dense trial satisfies
\[
L_0(W,z)-P_{5,2,0}(c)\le-\eta t^2/6+t^4=-\eta^2/144 .
\]

The trial has pointwise loss below \(50\) on \([0,1]^5\). Its frame trace is less than \(2.279\), so Cauchy–Schwarz bounds the absolute Gram row sums by \(\sqrt5\cdot2.279\). The centered score means are at most \(1/2\), and each prediction is below \(3.1\), giving loss below \(5(3.1)^2<50\). The all-active component bounds the capped sparse value below by \((1-S)^5P_{5,2,0}(c)\) and gives the trial a sparse loss upper bound \((1-S)^5 L_0(W,z)+50[1-(1-S)^5]\). For \(0\le S\le\eta^2/72000\), the dense improvement contributes strictly more than half its value. The extra sparse-support contribution is at most \(250S\le\eta^2/288\). Thus \(c^*(5,2,S)>h_+\) for \(0\le S\le10^{-25}\). Since \(h_+<\cos(\pi/6)\), the same packing and padding argument gives the bound for every \(m\ge5\). [Lean all-active comparison](../Formal/MAISSparseUniform.lean)

The quantitative command verifies 217 extra cells for \(T<1\), followed by 4,156 response boxes and 45,896 efficiency pieces. It leaves zero open boxes.

~~~text
node NeuralNetworkResearch/MAIS-O4/verify_dense_five_critical_cap.cjs --quantitative
~~~

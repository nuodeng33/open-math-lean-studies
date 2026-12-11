# Dense five-feature support onset and a competing acute-pair four-column family

Write \(h=\cos(\pi/5)\), \(r_4=1/\sqrt2\), and \(v=1/12\). For \(0\le S\le10^{-11}\), every unrestricted five-feature optimum stores all five features, and the first strict improvement over the optimally padded four-column solution begins in \([h+10^{-11},999/1000)\). The onset cap is algebraic for algebraic \(S\). At \(S=0\), its alternatives are a finite-length coexistence or a neutral insertion direction at a four-column optimum.

## 1. The unrestricted five-feature problem stores all five columns

Suppose \(P_{5,2,0}(1)=P_{4,2,0}(1)+v\). Any four-feature optimum then pads to an unrestricted five-feature optimum with a zero column and mean bias. It has four nonzero columns because the square trial beats every model with at most three stored features. Its scale and biases are stationary. At its frame \(F\), the Jensen padding argument forces \(F\succeq I\).

This gives exactly the hypotheses of the earlier compact stable-four row calculation. Write \(a_i=\|w_i\|^2\), \(T_i=w_i^\top Fw_i/a_i\), \(p_i=a_i/T_i\), and \(D=2-\sum_i p_i\ge0\). For an actual row excess gain \(\Delta_i\) over \(1/4+p_i/12\), the competitive square trial, the row cap calculation, and the trace budget give
\[
1\le T_i<1.107,\qquad a_i<0.96,\qquad \beta_i>1/100,\qquad
L_4=\frac16+\frac{D}{12}-\sum_i\Delta_i.
\]
The own-coordinate clip is shallow. A row with \(a_i\le0.21\) is affine and has \(\Delta_i\le0\). These bounds use the Jensen inequality, bias and scale stationarity, and the four-row comparison to the square trial. They hold before imposing any angular inequalities. [Stable-four compactness and row budget](DENSE-FIVE-CRITICAL-CAP.md)

**Five-column trial.** Put \(\tau=507/500\), \(a=4\tau/5\), \(b=\tau/5\), and \(\cos(2\theta)=1/4\). Use two strong columns \(\sqrt a(\cos\theta,\pm\sin\theta)\) and three weak columns \(\sqrt{2b/3}(0,1)\). The frame is \(\tau I\). The strong-to-strong and strong-to-weak Gram magnitudes are all \(b\). Each weak row's absolute Gram-row sum is \(4b<1\), so give it affine score mean \(1/2\). Give the two strong rows centered mean error \(e=-21/10000\). Their largest raw negative partner offset is \(d=(a+4b-1)/2-e\), with \(b<d<2b\) and \(d<a\). Integrating four uniform nuisance inputs gives strong-row cubic moment \([d^7-4(d-b)^7]/(840b^4)\). The trial improves on the affine rank floor \(1/4\) by
\[
G_5=
\frac{2(a+1)[d^7-4(d-b)^7]}{2520a^2b^4}
-\frac{(\tau-1)^2}{6}-2e^2
> \frac{3401}{10^7}.
\]
The arrangement has cap \(1\), since the weak lines coincide.

**Stable four-column exclusion.** The checker regenerates the 200 verified bin caps for the four-column actual gains, and partitions \(\sum p_i\le2\) into sorted index compositions \(i\ge j\ge k\ge l\) with \(i+j+k+l\le400\). If their ordinary cap sum is below \(3401/10^7\), that composition is excluded from matching the trial. The checker verifies that in every residual composition the weakest row \(l\) is affine. Its excess gain is at most zero.

In each of the other rows, the weakest partner satisfies \(u_{\rm weak}^2\le a_{\rm weak}/a_i\) by Cauchy–Schwarz. Thus the squared normalized nuisance vector, of sum \(\lambda=(1-p_i)/p_i\), majorizes
\[
\left(\frac{\lambda-z}{2},\,\frac{\lambda-z}{2},\,z\right),
\qquad
z=\min\left(\frac{\lambda}{3},\frac{1.107\,p_l^{\rm upper}}{a_i}\right).
\]
Indeed the actual smallest entry is at most \(z\), and the largest is at least half the remaining variance. Use the starred vector to bound the squared and cubic negative-part moments, since \(\beta_i>0\). Three squared-moment upper bounds contract \(m\) from \(m\ge1/2-0.0027(a_i+1)\) using the shallow bias equation. The cubic bound at the resulting lower \(m\), less the affine penalty \(p_i(T_i-1)^2/12\), then gives the conditional row cap. This calculation keeps the full response interval \(1\le T_i\le1.107\). The square and cubic equalization inequalities are the inherited secant comparisons. [Moment comparison](DENSE-PENTAGON-CAP.md#1-four-nuisance-row-envelopes)

The verifier checks every proposed cap on its continuous efficiency and response box. The residual compositions use only verified conditional caps or the inherited row cap. Their combined gains lie strictly below \(3401/10^7\), as do all coarse-rejected compositions. Thus the supposed stable padded optimum has loss greater than \(1/4-3401/10^7\), which contradicts the exact trial. It follows that
\[
P_{5,2,0}(1)<P_{4,2,0}(1)+v .
\]
At any positive-length support of size at most four the zero column costs at least \(v\), so this strict gap forces all five columns to be present in every unrestricted optimum. For small positive sparsity the same strict comparison follows by compact continuity with the dropped-feature variance \(v(S)=(1-S)/3-(1-S)^2/4\). [Compact attainment](ATTAINMENT-AND-PLANAR-JUMPS.md#1-a-common-compact-search-domain)

Run from the repository root to check the witness, all prerequisite row caps and the continuous boxes of every new conditional cap:

~~~text
node NeuralNetworkResearch/MAIS-O4/verify_dense_five_support_onset.cjs
~~~

The replay exits with status zero. It encloses the trial improvement in \([0.00034011472291107234,0.00034011472294821874]\). The largest ordinary cap sum among coarse-rejected compositions is \(340097/10^9\). The 15,429 residual compositions have cap sum at most \(339278/10^9\) after checking all 786 conditional caps in 224,010 interval cells. Both groups lie below the common threshold \(3401/10^7\).

## 2. An exact four-column obstruction to extending the square plateau

Choose \(\tau=1013/1000\), \(a=201\tau/250\), \(b=49\tau/250\), and \(e=-1/500\). For \(43/50\le c\le1\), take two columns of squared length \(a\) at angles \(\pm\theta\), and two columns of squared length \(b\) at angles \(\pi/2\pm\phi\), with
\[
\cos(2\phi)=c,\qquad a\cos(2\theta)=bc.
\]
The centered affine score means of the strong and weak rows are \(1/2+e\) and \(1/2\), respectively. The frame matrix is exactly \(\tau I\), since the off-diagonal terms cancel under reflection and the diagonal difference vanishes by the second angular equation. The weak pair attains the coherence \(c\). The strong correlation is \(bc/a\), and both strong-to-weak magnitudes are at most \(\sin(\theta+\phi)\). At \(c=43/50\), this last quantity is strictly smaller than \(43/50\), by the outward algebraic calculation below. Both angles decrease as \(c\) increases, and their sum is less than \(\pi/2\). Thus the cross-group correlations remain strictly below \(c\).

Reflect the individual nuisance uniforms in a row to take the off magnitudes positive. In each strong row, the three magnitudes are
\[
g_0=bc,\qquad g_\pm=\sqrt{ab}\,\sin(\theta\pm\phi),
\]
with the minus magnitude understood in absolute value. The weak rows have the same off magnitudes, one in each group. The sum of their squares is \(ab\). Hence the weak row sum is at most \(b+\sqrt{3ab}<1\), which avoids any clipping at centered mean \(1/2\). For the strong rows the maximum negative partner offset is below \(a\), because \((a+\sqrt{3ab}-1)/2-e<a\). The full loss is therefore
\[
\frac16+\frac{(\tau-1)^2}{6}+2e^2
-\frac{2(a+1)}{3a^2}\mathbb E\left[\left(\frac{a-1}{2}-e+\sum_{j=0,+,-}g_j(Y_j-1/2)\right)_+^3\right].
\]
The distribution of the centered nuisance allows either sign in front of the sum.

At \(c=43/50\) the outward replay encloses this loss in
\[
[0.1663927678067269,\ 0.16639276780682904].
\]
Thus it beats the exact dense square-cap value, whose lower bound is \(0.16639391579\), by more than \(1.147\cdot10^{-6}\). In particular \(P_{5,2,0}(43/50)<P_{5,2,0}(r_4)\) even when the trial drops its fifth column. This excludes an extension of the square plateau through the wider cap. It does not identify a global four-column minimizer there. [Square value](DENSE-FOUR-LINE-CAP.md)

For fixed \(a,b,e\) in this construction the family loss strictly decreases with \(c\). Put \(r=b/a<1/3\), and let \(x_0,x_\pm\) be the squared strong off magnitudes. They have sum \(ab\) and
\[
x_0=b^2c^2,\qquad
x_\pm=\frac{ab}{2}\left(1-rc^2\pm\sqrt{(1-r^2c^2)(1-c^2)}\right).
\]
The largest entry is \(x_+\). Indeed it decreases with \(c\) and stays above \(x_0\), since \(x_+(1)\ge x_0(1)\) for \(r\le1/3\). The other two increase. For \(x_-\), the required derivative follows from
\[
[(1+r^2)-2r^2c^2]^2-4r^2(1-r^2c^2)(1-c^2)=(1-r^2)^2.
\]
The squared vector therefore becomes more equal in majorization order as \(c\) increases. The cubic positive-part moment grows under this operation. Strictness follows from the pair secant proof whenever the conditional threshold intersects the interior of the pair's support. For nonpositive shift \(-t\) the secant uses \(f(z)=(\sqrt z/2-t)_+^5\), with \(f'''(z)=15(z-4t^2)^2/(256z^{5/2})>0\) on \(z>4t^2\). A positive shift gives the same comparison by symmetry after subtracting the cubic polynomial determined by the variance. The strong rows clip on a set of positive measure at \(43/50\) and at all larger caps, since the sum of the off magnitudes increases under the same majorization. Averaging over the third uniform preserves a strict inequality for every nontrivial transfer from the largest squared magnitude to either smaller one. [Pairwise moment comparison](DENSE-PENTAGON-CAP.md#1-four-nuisance-row-envelopes)

Thus, within this reflection-tight family and the displayed affine/shallow chambers, the acute weak pair uses the largest allowed correlation whenever its cross-group angles remain slack. A further exact scale profile leaves two scalar variables. Write \(a=\tau a_0\), \(b=\tau(1-a_0)\), \(m=1/2+e=\tau\zeta\), and \(K=J_3^\circ(a_0/2-\zeta)/(3a_0^2)\), where \(J_3^\circ\) uses the off magnitudes divided by \(\tau\). Then
\[
L=\frac56+\left(\frac16+2\zeta^2-2a_0K\right)\tau^2-
\left(\frac13+2\zeta+2K\right)\tau.
\]
The coefficient of \(\tau^2\) is positive. At fixed \(a_0,\zeta,c\) the strong predictions scale with \(\tau\), and the weak affine rows have fixed mean and scale only in their centered linear term, so this coefficient is a sum of nonzero quadratic squared-loss coefficients. The common scale is the usual vertex of the quadratic, clipped to its chamber's feasible scale interval. This gives an explicit two-scalar selector for this subset of four-column competitors. Global symmetry is still unproved.

Replay the witness from the repository root:

~~~text
node NeuralNetworkResearch/MAIS-O4/verify_dense_acute_pair_obstruction.cjs
~~~

The same exact replay proves a feasible fifth-column descent throughout \(43/50\le c\le1\) for this fixed-length family. Insert the fifth line on the horizontal axis, between the strong pair. Its correlations to the strong and weak lines are respectively \(\cos\theta\) and \(\sin\phi\), both strictly below \(43/50\). The weak rows are affine. For either strong row, let \(\kappa=(a+1)J_1/a^2=1-H\), where \(J_1\) is the first negative-part moment of its raw partner offset. The new-column quadratic bracket along this axis is
\[
2\tau-2-(a+bc)\kappa.
\]
Here \(2a\cos^2\theta=a+bc\) is the sum of the strong squared projections. The outward interval cover of the full cap range uses three cells and gives bracket at most \(-0.0034118517297081173\). Hence this four-column family cannot be a padded local optimum of the five-feature problem at any of those caps.

## 3. The exact support-onset alternative

Set \(A(c)=P_{4,2,0}(c)+v-P_{5,2,0}(c)\ge0\). The no-five theorem gives \(A=0\) through \(h+10^{-11}\), and Section 4 gives \(A(999/1000)>0\). The exact gap-face stationary selection and compact planar attained value make \(A\) continuous and semialgebraic on \((h,1]\). The first positive component has a left endpoint \(c_{\rm on}\in[h+10^{-11},999/1000)\) with \(A(c_{\rm on})=0\). The endpoint is algebraic because the dense parameters and the defining cap and stationary equations are algebraic. [Dense no-five theorem](DENSE-PENTAGON-FOURIER-LOCALIZATION.md) · [Planar stationary selector](PLANAR-STATIONARY-FRONTIER.md) · [Planar cap continuity](PLANAR-CONTINUITY-AND-SWITCH.md)

For a four-column optimum \(W\) at cap \(c\), put \(\alpha=\arccos c\) and order its projective directions cyclically. In the gap \((\theta_j,\theta_{j+1})\), the allowed directions of one new column are
\[
[\theta_j+\alpha,\theta_{j+1}-\alpha],
\]
with an empty interval if the gap is shorter than \(2\alpha\). All other coherence inequalities then follow from the gap constraints for the five ordered lines. Define \(B=\sum_{i=1}^4(1+H_i)w_iw_i^\top\), where \(H_i\) is half the raw-bias second derivative at the old optimum. The second-order coefficient of adding a fifth column \(t u\) in a legal unit direction is \(v(u^\top B u-2)t^2\), with old centered biases fixed and the new row given mean \(1/2\). Hence \(A(c)>0\) if one such optimizer has a legal direction with \(u^\top B u<2\). The minimum on each allowed arc is attained at an endpoint or at an eigenvector of the smaller eigenvalue if it lies in the arc.

At \(c_{\rm on}\) one of the following must occur:

1. A five-nonzero-column optimizer and a padded four-column optimizer coexist.
2. A four-column optimizer has a legal insertion direction with \(u^\top B u=2\).

To prove this, take \(c_j\downarrow c_{\rm on}\) in the first strict-gap component and choose five-column optima at those caps. Compactness gives a limit at \(c_{\rm on}\). If every column remains nonzero, it gives the first case. Since the square trial beats every three-column choice even with the cap removed, a limit with vanished columns has exactly one vanished column. Relabel it as \(z_j\), write \(t_j=\|z_j\|\), and pass to a limit \(u_j=z_j/t_j\to u\). Its four-column block at the limit is itself optimal at \(c_{\rm on}\), and \(u\) is a legal insertion direction by closedness of the pair constraints against each nonzero old column.

When removing \(z_j\) from a strict-gap solution, shift each old bias to preserve its centered score mean. Those four retained rows have loss at least \(P_{4,2,0}(c_j)\). The new row's bias tends to \(1/2\) by compactness and uniqueness of the best constant prediction. The row is therefore uniformly affine for large \(j\), and its optimal bias gives that mean exactly. For the old rows, the own-integrated loss is piecewise \(C^2\) in the intercept with bounded second derivatives as long as the own slope is bounded away from zero. At the limit \(c_{\rm on}<1\) the old columns have distinct projective directions, so every old row has a nonzero nuisance coefficient. Conditioning on that partner provides a continuous intercept distribution and a neighborhood where the averaged bias second derivatives are continuous, including at the clipping knots. The centered padding expansion is consequently uniform along this sequence. Dividing the negative difference between the five-feature optimum and the loss of its own retained rows plus \(v\) by \(t_j^2\) gives \(v(u^\top B u-2)\le0\). At \(c_{\rm on}\), \(A=0\) precludes a strictly negative quadratic in any legal direction of any four-column optimizer. Thus equality holds.

In particular, if all four-column optimizers at \(c_{\rm on}\) have either empty insertion arcs or strictly positive insertion quadratic cost, then the smallest squared column length of the five-column optima is uniformly bounded away from zero just to the right of the transition. The alternatives are finite-length coexistence or a zero minimum of \(u^\top(B-2I)u\) on an insertion arc.

## 4. A uniform five-column gain at caps \(999/1000\) and \(1\)

Fix a dense four-column optimum at \(c=999/1000\) or \(c=1\). Write \(\alpha=\arccos(999/1000)\). At the first cap, the four arcs of illegal directions on the projective circle have total length at most \(8\alpha<\pi\). The minimum eigenline of \(F\) is within distance \(4\alpha\) of a legal line, since each component of the illegal union has length at most \(8\alpha\). At the second cap every direction is legal.

Suppose \(\lambda_{\min}\le0.99\). The common-scale bound gives \(\tau=\operatorname{tr}F/2<1.139\), and \(s=\sin^2(4\alpha)<4/125\). A legal insertion direction \(u\) therefore has
\[
u^\top F u\le\lambda_{\min}+2(\tau-\lambda_{\min})s
< 0.99+2(1.139-0.99)(4/125)<1-1/2500.
\]
Choose the new column \(tu\) with \(t=1/50\), keeping the centered biases of the old rows and setting the new row's score mean to \(1/2\). The new row is affine everywhere on the input cube. Indeed its absolute Gram row sum is at most \(t^2+2t\sqrt{\lambda_{\max}}<1\) by \(\lambda_{\max}\le2\tau\). The Jensen padding bound gives a loss decrease of at least \(v/2500^2=1/75000000\).

In the other case \(\lambda_{\min}>0.99\), the upper eigenvalue satisfies \(\lambda_{\max}<1.17\). Retain the anisotropy term in the common-scale argument, writing \(\rho=(\tau-\lambda_{\min})/\tau<0.131\). With \(x=\lambda_{\max}\) and \(y=\lambda_{\min}\), the bound is
\[
\frac{x^2+y^2}{x+y}-1
=\tau(1+\rho^2)-1
\le0.0081\sqrt{8(1+\rho^2)}\,[\tau\sqrt{2(1+\rho)}+2]
<0.086 .
\]
Here \(0.99<y\le x<2(1.139)-0.99\). The quotient increases with \(x\) for \(x\ge y\), and increases with \(y\) throughout these bounds since \(y^2+2xy-x^2>0\). If \(x\ge1.17\), its value minus one is at least \(0.0875\), a contradiction. Thus the same shallow-clip and affine-row bounds apply. Replaying the inherited row caps on the extra \(T\in[0.99,1]\) strip and including that strip in the intercept and trace budget gives
\[
\operatorname{tr}F<2.107,\qquad T<1.117,\qquad a<0.96,\qquad \beta>1/100.
\]
[Scale and row bounds](DENSE-FIVE-CRITICAL-CAP.md#1-padding-stability-and-the-compact-domain)

The scalar steps bounding the two eigenvalues are kernel-checked in [MAISO4RowEfficiency.lean](../Formal/MAISO4RowEfficiency.lean#L379). The projective-arc argument and the interval cover above use the classical proof and replay.

At this refined response bound, a row with \(p\le0.22\) has actual gain \(\Delta\le0\). In fact the raw clipping offset is bounded above by
\[
D_{\max}(a)=\frac{a+\sqrt{3a(1.117-a)}-1}{2}+0.0027(a+1).
\]
This is concave and increasing up to \(a=0.22\), where it is negative and has derivative less than \(6/5\). When \(a>0.22\), the tangent bound and \(a=pT\) give \((D_{\max})_+\le(6/5)(a-0.22)\le(6/5)p(T-1)\). The shallow clipping saving is at most \((17/2)(6/5)^3p^3(T-1)^3\), since \((a+1)/(3a^2)\le17/2\) in this range. Using \(p\le0.22\) and \(T-1<0.117\), this is bounded by the affine penalty \(p(T-1)^2/12\).

For the new five-column trial take \(\tau=507/500\), \(a=797\tau/1000\), and \(b=\tau-a\). Put the two strong columns of squared length \(a\) at angles \(\pm\theta\), and the three weak columns of squared length \(2b/3\) at angles \(\pi/2-\alpha,\pi/2,\pi/2+\alpha\). Impose
\[
a\cos(2\theta)=\frac b3[1+2\cos(2\alpha)].
\]
This balances the diagonal entries of the frame, so it is \(\tau I\). The adjacent weak lines attain \(c\), and the remaining pair correlations are at most \(c\). The weak rows are affine because their absolute row sums are at most \(\sqrt{5(2b/3)\tau}<1\). Give them score mean \(1/2\) and the strong rows score mean \(1/2-21/10000\). The strong row clips shallowly. The same centered cubic moment formula as in Section 1 yields a trial gain over \(1/4\) greater than \(3397/10^7\).

The sorted efficiency composition check uses the expanded response interval and the nonpositive gain bound for \(p\le0.22\). For every composition whose ordinary cap sum reaches the trial threshold, the weakest partner lies in this nonpositive-gain range. The replay checks the conditional gain caps for the other three rows over their full continuous boxes. All four-row gains sum to less than \(3397/10^7\). The trial gain exceeds this threshold by more than \(1/75000000\), which gives the same uniform loss decrease as in the small-eigenvalue case at both caps.

Both dense witnesses have total pointwise loss below \(40\) on the unit cube. For the insertion witness, the old four-column frame has trace below \(2.278\), so the old absolute Gram row sums are at most \(2(2.278)\). The centered old biases have magnitude at most \(1/2+0.0027(1+2.278)<0.509\), and adding the new column shifts any row score by at most \(t\sqrt{2.278}/2<0.016\). Each old row therefore costs less than \(8\), and the affine fifth row costs at most one. For the fixed tight trial, the common frame eigenvalue \(507/500\) and the displayed centered biases give a smaller pointwise bound.

Fix the appropriate dense witness for each cap. The all-active component bounds the four-column optimum below by \(q^4P_{4,2,0}(c)\), while the witness loss increases by at most \(5(40)S\). For \(S\le10^{-11}\), the dropped variance \(v(S)\) is at least \(v\), and \(4P_{4,2,0}(c)\le2/3\) by the square trial. It follows that
\[
P_{4,2,S}(c)+v(S)-P_{5,2,S}(c)
\ge\frac1{75000000}-(200+2/3)S>10^{-8}.
\]
This forces five nonzero columns in every optimizer at both caps. The [right-hand pentagon reduction](DENSE-PENTAGON-FOURIER-LOCALIZATION.md) gives equality with the padded four-column optimum through \(h+10^{-11}\), so the first positive component is in the stated onset interval. In particular every \(m\ge5\) has \(c^*(m,2,S)>h+10^{-11}\) on \(0\le S\le10^{-11}\). Packing limits the support to five at \(h+10^{-11}\), and the improving five-column witness pads to the larger width. [Lean all-active bounds](../Formal/MAISSparseUniform.lean)

~~~text
node NeuralNetworkResearch/MAIS-O4/verify_dense_five_support_onset.cjs --finite-cap
~~~

The replay encloses the five-column gain in \([0.0003397469091215344,0.0003397469092584473]\). The ordinary caps require 217 additional cells for \(T<1\). The trace budget gives \(\operatorname{tr}F\le2.1062161450002272\), and the largest coarse-rejected cap sum is \(339699/10^9\). The 16,567 residual compositions have cap sum at most \(338933/10^9\) after checking 827 conditional caps in 395,821 interval cells.

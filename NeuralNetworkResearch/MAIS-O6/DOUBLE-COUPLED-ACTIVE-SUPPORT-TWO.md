# Both-sided support-two coupling with four active offsets

Consider an exact single-frequency fit at order five and width nine with occupancy \((4,4,1)\), both-sided coupling, and scalar quotient support two in both orbits. Assume that all four auxiliary offsets are nonzero, neither orbit has a repeated auxiliary harmonic shape, and neither has [a principal landing](DOUBLE-COUPLED-PRINCIPAL-LANDING.md). Then \(\lambda\ge 103/2\). The proof allows either orbit to have harmonic rank three, including when both auxiliary ratios coincide.

Use the [output and principal-pair normalization](DOUBLE-COUPLED-FULL-HARMONIC-RANK.md#intersection-and-quotient-support). The output span of orbit \(A\) is \(E_A\oplus L_B\), with \(E_A\) its mixed target plane, and likewise for \(B\). The intersection \(I=L_A\oplus L_B\) has dimension two. Write \(V_1,V_2\) and \(W_1,W_2\) for the two auxiliary readout bases of \(I\), and \(d_i,e_i\) for their offsets. Each principal pair has zero offsets and homogeneous forms \(x_1+\sigma y_1,x_2-\sigma y_2\) or \(x_1+\tau y_1,x_2-\tau y_2\), with \(\sigma,\tau>0\). The two bilateral auxiliary ratios in a principal frame are denoted by \(r_i,s_i\). We take \(A\) to have frequency one and \(B\) frequency two. The forward doubling alias preserves complex codes and the reverse alias conjugates them.

## Geometry of the auxiliary bases

Both auxiliary slots in each orbit are bilateral. Suppose otherwise that an \(A\) auxiliary has only its left input nonzero. The other auxiliary has a bilateral, nonprincipal mixed matrix, since the diagonal mixed rank is three. Its readout is on \(L_A\): it alone gives the mixed coefficient off the principal axes. The \(A\) right fundamental and right doubled outputs each have rank one on \(L_A\). Thus the same is true of the matching \(B\) right doubled and right fundamental outputs.

If both \(B\) auxiliary right vectors are nonzero, they are parallel by the rank-one fundamental condition and independence of the readouts. If both are bilateral, their left vectors are also parallel in the \(B\) principal frame. Their squared left axis \(E\) is nonreal, since otherwise every mixed matrix is diagonal. Their signed ratios \(s_1,s_2\) are distinct by nonrepetition. Their right doubled codes \(s_i^2 E-s_i\tau\) are independent over \(\mathbb R\), contradicting rank one. If one is unilateral on the right, the right codes are proportional to \(E\) and \(s^2 E-s\tau\), which are again independent because the bilateral row must be nonprincipal. If only one \(B\) auxiliary has a right vector, it must be the nonprincipal bilateral row and its readout lies on \(L_B\), contradicting that the right fundamental line is \(L_A\). The same argument applies to a unilateral slot on the right.

The two auxiliary left axes, and therefore the two right axes, are independent in each orbit. Indeed, if the \(A\) axes coincide, the combined \(A\) fundamental has rank two since the ratios differ, and each of its side projections has rank one. Write \(E_i=b_i^2\) for the unit doubled left codes of the \(B\) auxiliaries in its principal coordinates. As in the [doubled-code calculation](DOUBLE-COUPLED-ZERO-OFFSET.md), after the principal mixed trace subtraction their two side codes are
\[
L_i=E_i-s_i/\tau,\qquad
R_i=s_i^2 E_i-s_i\tau=-s_i\tau E_i\overline{L_i}.
\]
They are all nonzero because there is no principal landing. The rank-one condition on each side makes \(L_1,L_2\) and \(R_1,R_2\) real-collinear, so \(E_1=\pm E_2\). These codes are nonreal by the mixed rank condition. If they agree, left collinearity forces equal ratios and repeated shapes. If they are opposite, left collinearity forces \(s_2=-s_1\). Then both full doubled pairs are proportional, contradicting the rank-two combined \(A\) fundamental.

In each orbit let \(M_k\) be the auxiliary mean map from the left plane to the right plane. Its eigenvectors are the independent auxiliary left axes and its eigenvalues their signed ratios. Its graph intersects the principal mean graph in dimension \(4-\operatorname{rank}Z_k\), where \(Z_k\) is the four-row harmonic matrix. The absence of principal landings gives harmonic rank at least three. If the rank is three, set \(a_i=e^{\mathrm i\theta_i}\) for the auxiliary unit left codes in the orbit's principal frame, and write \(L_i=a_i^2-r_i/\sigma\) in orbit \(A\). Then
\[
L_i/a_i=\ell_i e^{\mathrm i\delta},\qquad
R_i/a_i=-\sigma r_i\ell_i e^{-\mathrm i\delta},
\tag{1}
\]
for common \(\delta\) and real nonzero \(\ell_i\). Indeed, on the formal plane \(x_1=-\sigma y_1,\ x_2=\sigma y_2\) the auxiliary linear forms restrict to the vectors \(-\sigma\overline{L_i/a_i}\) on the free \(y\) coordinates. The rank-three condition says these restrictions are collinear. There is a corresponding formula in \(B\).

Suppose a rank-three orbit has distinct auxiliary ratios. Exactly one shared auxiliary readout line is impossible. If exactly one were shared, projecting the coupling to \(I\) modulo that line would match a single doubled pair of this orbit with one auxiliary fundamental of the other orbit. In the other orbit's principal frame, (1) writes the doubled pairs as
\[
(\ell_i O_L a_i,-\sigma r_i\ell_i O_R a_i)
\]
for orthogonal conversions \(O_L,O_R\) with the same determinant. The conversions include the fixed principal coordinate phases and any common alias conjugation. In the matched pair the two side axes must be parallel, so the rotation \(O_R O_L^{-1}\) is \(\pm\mathrm{Id}\). Both left axes \(O_L a_i\) are then eigenaxes of the opposite auxiliary mean map with distinct eigenvalues. Exactness matches each doubled form with the unique auxiliary mean form on that axis. Comparing their independent shape coefficients forces both readout lines to be shared.

An equal-ratio rank-three orbit can face only another equal-ratio rank-three orbit. In fact, if its common ratio is \(r\), the rank-three condition gives \(r=\pm\sigma\), so its doubled mean map is \(r^2\mathrm{Id}\) in the inherited frame. The opposite auxiliary mean map is therefore a scaled rotation. Its eigenvalues are real, which forces its map to be scalar, with a common ratio \(s\). The opposite doubled mean map has the real positive eigenvalue \(s^2\) on \(b_1^2-b_2^2\) in its inherited frame, by subtracting the two doubled-code equations at the common ratio \(s\). It is also a scaled rotation because the first auxiliary mean map is scalar. Hence it is \(s^2\mathrm{Id}\), which forces \(s^2=\tau^2\). Comparing magnitudes in the two doubled mean maps gives \(|s|=\sigma^2\) and \(|r|=\tau^2\). Thus \(\sigma=\tau=1\).

## The rank count before pure harmonic increments

Let \(c\) be the number of shared auxiliary readout lines. The [off-diagonal and supported rank calculation](DOUBLE-COUPLED-FULL-HARMONIC-RANK.md#projected-and-supported-rank-counts) gives \(45\) square ranks, \(32-2c\) off-diagonal mixed ranks, six additional constant-channel ranks, and four mixed-skew ranks on \(I\). The auxiliary offset ranks beyond the squares are three if \(c\le 1\) and two if \(c=2\): the real endomorphisms preserving the auxiliary readout lines have dimension one and two, respectively. These calculations require the two side bases and all four offsets to be nondegenerate, as established or assumed above. The pure square part modulo constants projects isomorphically onto the auxiliary mean plane of each orbit, as in the [pure square calculation](DOUBLE-COUPLED-FULL-HARMONIC-RANK.md#pure-terms-from-the-square-span).

Each principal quotient channel contributes at least four further ranks, or five with independent auxiliary-square restrictions. To see the distinction, in the scalar channel let \(\mathcal T_k\) be the nine-dimensional space of own principal-pair input variations together with the constant. This is the image of polynomials in the ideal of the two principal linear forms, together with the constants, under the degree-two Fourier identification. Quadratic input-side radial relations become constants. The same-orbit intersection with the scalar square span has dimension six, since the opposite mixed projection has rank three. Quotienting this six-dimensional space by its intersection with \(\mathcal T_k\) is equivalent to restricting to the principal zero plane, modulo constants and restricted radials. A nonzero auxiliary square restriction has a nonradial rank-one quadratic part. With harmonic rank four the two linear restrictions are independent, so their shifted squares are independent modulo radials and constants by their linear parts. With rank three write the restrictions as \(\ell_i h+d_i\) after absorbing a common nonzero factor into \(h\), using (1). Their shifted squares are independent modulo radials and constants exactly when \(d_1/\ell_1\ne d_2/\ell_2\). Call the equality a weak restriction.

The two orbits cannot both have weak restrictions. In that case both are rank three. Express their left doubled codes in physical coordinates as \(\eta_A\ell_i a_i^{\rm phys}\) in \(B\) and \(\eta_B\ell'_j\overline{b_j^{\rm phys}}\) in \(A\), with fixed unit phases \(\eta_A,\eta_B\). The left coupling equations are
\[
 \eta_A\sum_i V_i\ell_i a_i^{\rm phys}
       =-4\sum_j W_j e_j b_j^{\rm phys},\qquad
 \eta_B\sum_j W_j\ell'_j\overline{b_j^{\rm phys}}
       =-4\sum_i V_i d_i a_i^{\rm phys}.
\]
If both restrictions were weak, \(\ell_i/d_i\) and \(\ell'_j/e_j\) would each be constant. Conjugate the first equation and substitute into the second. Independence of \(V_1,V_2\) would force \(a_i^{\rm phys}/\overline{a_i^{\rm phys}}\) to be independent of \(i\), contrary to independent left axes.

The baseline ranks before further supported pure variations are therefore at least \(99,97,94\) for \(c=0,1,2\), respectively. With \(c=2\) and no weak restriction, the baseline is at least \(95\). Subsequent supported pure increments are tested in
\[
\mathcal Q=(\mathcal F_A/W_A)\oplus(\mathcal F_B/W_B),
\]
where \(\mathcal F_k\) is its four-dimensional fundamental space and \(W_k\) is its auxiliary mean plane. These tests kill the earlier pure square and offset images. The earlier projected-channel ranks and mixed ranks are counted separately.

If a rank-three orbit has distinct ratios and \(c=0\), its two two-dimensional [auxiliary harmonic graphs](DOUBLE-COUPLED-FULL-HARMONIC-RANK.md#dimensions-of-the-auxiliary-harmonic-images) on independent readout lines add four ranks to \(99\). The argument for the graph uses only independent side axes, distinct ratios and nonzero offsets, since its own quotient is given by \(2d_i(\delta y-M_k\delta x)\) and the scaling direction projects to zero. When both harmonic ranks are four, the [full-rank theorem](DOUBLE-COUPLED-FULL-HARMONIC-RANK.md) applies. It remains to consider equal-ratio rank three and the two-shared-line case.

## Equal-ratio rank three and at most one shared line

Both ratio magnitudes and principal ratio magnitudes are now one. Choose the positive-ratio principal slot first in each orbit. In physical Fourier axes the auxiliary right code is a fixed phase \(e^{\mathrm i\mu_k}\) times the left code, and the two principal ratios are the same phase and its negative. Coupling gives \(\mu_B=2\mu_A\), \(\mu_A=-2\mu_B\) modulo \(2\pi\). Thus we can write the right coordinates after a cyclic shift so that the auxiliary left and right codes coincide in both orbits, preserving the product and doubling formulas. For a left code \(z\) write \(S_z=X_z+Y_z\), \(T_z=X_z-Y_z\), where \(X_z,Y_z\) are its real harmonic functions of the left and right input. The auxiliary mean plane consists of the \(S_z\), and the odd pure coefficients in \(T_z\) identify its quotient with \(\mathbb C\).

Let the physical \(A\) auxiliary left codes be \(u_i\), and let \(P\) be the first principal left code, all unit. The principal forms are \(S_P,T_{\mathrm iP}\). The difference between their readouts is \(-V_1-V_2\). Suppress common scales in the model derivative. In the two odd pure quotients one obtains the following four \(A\) variations:

- On \(V_i\), the product \((S_{u_i}+d_i)T_{u_i}\) gives \((d_i u_i,u_i^2/2)\).
- The principal radial variations give \((0,P^2)\) on each of \(V_1,V_2\), after a common rescaling.
- Both principal angular products \(S_P T_{\mathrm iP}\) are the same scalar function. Combining them using their readout difference and adding \((S_{u_i}+d_i)T_{\mathrm i u_i}\) on \(V_i\) cancels their mixed skew, since each ordered unit axis and quarter-turn has determinant one. The resulting two quotient codes on \(V_i\) are \((\mathrm i d_i u_i,\mathrm i(u_i^2-P^2)/2)\).

The two slot variations, the radial and the corrected angular variation are independent: the two slot variations have independent output lines and their own-axis components are parallel to \(u_i\); the angular variation has a perpendicular own-axis component; and the radial has only opposite-orbit content. This gives four ranks beyond the baseline \(99\) for \(c=0\). The corresponding \(B\) formulas exchange the orbits and conjugate the doubled codes.

Suppose \(c=1\) and write \(W_1=\gamma V_1,\ W_2=xV_1+yV_2\) with \(\gamma xy\ne0\). Let \(v_i\) be the unit \(B\) auxiliary codes and \(Q\) its first principal code. In the quotient of \(I\) by the common line the two unshared slots are paired. Write \((u,v,d,e)=(u_2,v_2,d_2,e_2)\). Exactness gives
\[
u^2-P^2=-4ye\,v,\qquad
\overline{v^2-Q^2}=-4(d/y)u .
\]
Writing \(q_A,q_B\) for the odd quotient codes, the three \(A\) directions surviving this projection span the real hyperplane
\[
\operatorname{Im}\big[(q_B/v+(2ye/d)q_A/u)\overline{P^2/v}\big]=0.
\]
For example, the slot and angular responses have the respective real and imaginary coefficients \(q_A/u=d(t+\mathrm i h)\); substitution leaves a real multiple of \(P^2/v\), with a free radial coefficient. The \(B\) hyperplane is
\[
\operatorname{Im}\big[(q_A/u+(2d/(ye))\overline{q_B/v})
                  \overline{\overline{Q}^2/u}\big]=0 .
\]
The ratios of the norms of their \(q_A\) and \(q_B\) normal coefficients are \(|2ye/d|\) and \(|ye/(2d)|\), so the two hyperplanes span the full four-dimensional quotient.

On the shared line the slot vectors \((d_1u_1,u_1^2/2)\) and \((\bar v_1^2/2,e_1v_1)\) are independent. If they were proportional, \(v_1\parallel u_1^2\), \(u_1\parallel\bar v_1^2\) and \(|d_1e_1|=1/4\). Let \(\theta=\arg(u_2/u_1)\) and \(\psi=\arg(v_2/v_1)\), with both sines nonzero. Subtract the two forward doubled equations after expanding in the \(V\) basis, then project the difference perpendicular to \(v_2\). This gives
\[
|4\gamma e_1|
=\left|\frac{2\sin\theta\cos(\theta-\psi)}{\sin\psi}\right|.
\]
The reverse equations in the \(W\) basis give
\[
|4d_1/\gamma|
=\left|\frac{2\sin\psi\cos(\theta+\psi)}{\sin\theta}\right|.
\]
For example, the first uses \(\operatorname{Im}((1-e^{2\mathrm i\theta})e^{-\mathrm i\psi})=-2\sin\theta\cos(\theta-\psi)\) in the \(u_1^2\) phase, and \(v_1\) is on that same axis. The reverse uses the conjugated doubles. Their product is less than four unless both \(\theta,\psi\) are \(\pi/2\) modulo \(\pi\). In that exceptional case \(u_2^2=-u_1^2\) and \(v_2\perp u_1^2\). The forward difference equation forces \(x=y\) and \(4\gamma e_1 v_1=-2u_1^2\). Then \(P^2=u_1^2+4\gamma e_1v_1+4xe_2v_2\) has a component of magnitude one along \(u_1^2\) and a nonzero perpendicular component, inconsistent with unit length. Thus the shared line adds two to the four quotient ranks. The total is at least \(97+6=103\).

## Two shared lines

Index the slots so \(W_i=c_iV_i\) with \(c_i\ne0\). The [scalar coupling and orthogonality argument](DOUBLE-COUPLED-FULL-HARMONIC-RANK.md#scalar-coupling-and-orthogonal-auxiliary-axes) applies before its full-rank conclusion, including equal ratios. In particular \(\sigma\tau=1\), both auxiliary axis pairs are orthogonal, and \(s_i=\epsilon\sigma r_i\) for one common sign \(\epsilon\). The equation for the determinant of the difference between the principal and auxiliary mean maps makes both harmonic ranks three. With distinct ratios the [paired graph planes and radial direction](DOUBLE-COUPLED-FULL-HARMONIC-RANK.md#the-paired-harmonic-planes-and-a-radial-direction) supply seven supported pure ranks, six from the two graph sums and one from the radial. These supported calculations use only the scalar coupling. A weak restriction changes the baseline by one, not the seven supported increments.

For equal ratios, use the odd variables just defined. Normalize the two quotient components on line \(i\) by \(d_i u_i,c_i e_i v_i\), respectively. Let \(\theta_i=\arg(u_i/P)\), \(\psi_i=\arg(v_i/Q)\), and put \(k_i=\cot\theta_i,\ k_i'=-\cot\psi_i\). Orthogonality and mixed rank three imply the angles avoid both principal axes and
\[
k_2=-1/k_1,\qquad k_2'=-1/k_1'.
\]
The real and imaginary parts of the paired doubled equations give
\[
\frac{P^2}{v_i}=2c_i e_i(1+\mathrm i k_i),\qquad
\frac{\bar Q^2}{u_i}=\frac{2d_i}{c_i}(1+\mathrm i k_i').
\]
Indeed \(P^2/v_i\) and \(u_i^2/v_i\) are distinct unit points with the same imaginary part and a real difference \(4c_i e_i\). Their imaginary-to-real ratio for \(P^2/v_i\) is \(\cot\theta_i\) by \(1/(1-e^{2\mathrm i\theta_i})=(1+\mathrm i\cot\theta_i)/2\). The reverse formula conjugates the angle.

The two per-line slot directions in these coordinates can be written
\[
(1,-1+\mathrm i k_i),\qquad (-1+\mathrm i k_i',1).
\]
They are independent. Beyond them the real test on a pair \((A_i,B_i)\) is \(\operatorname{Re}(A_i+B_i)\); on purely imaginary pairs the other quotient test is \(k_i\operatorname{Im}A_i-k_i'\operatorname{Im}B_i\), which kills the purely imaginary combination of the slot directions. The two corrected angular responses are \(\mathrm i(1,-2)\) and \(\mathrm i(2,1)\) on each line. Their imaginary tests are the vectors \(k+2k'\) and \(2k-k'\). The respective radial responses are \((0,2+2\mathrm i k_i)\) and \((2+2\mathrm i k_i',0)\). Both have the same nonzero vector of real tests. If \(k,k'\) are independent, the two angular responses fill the imaginary quotient. If they are proportional, then \(k'=\pm k\) by the orthogonality identities. The difference of the radials has imaginary test \(4k_i k_i'\) on line \(i\). This vector has the same sign on both lines and is independent of the nonzero angular test with opposite signs. In either case the four slot directions, two imaginary quotient directions and one real direction give seven more ranks, as with distinct ratios.

### The remaining cross-null scalar

The two nonprincipal mixed target directions in \(I\) are linearly independent. In the orthogonal auxiliary axes these are proportional to \(r_1V_1-r_2V_2\) and \(s_1 c_1 V_1-s_2 c_2V_2\). Since \(s_i/r_i\) is common, this forces \(c_1\ne c_2\). Their independence also supplies a two-dimensional local analytic exact family with fixed harmonic shapes and \(c_1,c_2\) varying independently. Solve the two mixed equations for \(V_1,V_2\) and then the primary diagonal equations for the principal readouts. Keep \(c_i e_i,d_i/c_i\) fixed as prescribed by the paired pure equations. The constant unit absorbs the change in constant output.

For distinct ratios the remaining supported cross-null test is the difference of the matched line tests modulo the radial direction in the [paired cubic calculation](DOUBLE-COUPLED-FULL-HARMONIC-RANK.md#the-cross-null-scalars-and-a-simple-root-normal-term). On line \(i\) it is a nonzero smooth multiple of
\[
P_i(c_i)=K_i c_i^3-2K_i v_i c_i^2-2u_i c_i+1,
\]
with \(K_i>0\) and fixed shape parameters \(u_i,v_i\). The radial has nonzero test on both lines; thus any nonzero cubic adds one rank, and at least one cubic has only simple roots by that calculation.

For equal ratios the cross-null variation can be taken to be the odd function \(-(S_{u_i}+d_i)T_{v_i}-(S_{v_i}+e_i)T_{u_i}\) in the two frequency blocks on line \(V_i\). Its off-diagonal mixed terms cancel. Its two odd Fourier codes are \(-\bar u_i v_i-e_i u_i\) and \(-\bar u_i\bar v_i-d_i v_i\), since the difference alias preserves frequency one and the sum alias conjugates frequency two. Its real test in the normalized quotient is consequently
\[
\frac{2c_i e_i-e_i}{d_i}
+\frac{2d_i/c_i-d_i}{c_i e_i}
=-\frac{e_i}{d_i}\big(K_i c_i^3-2K_i c_i^2-2c_i+1\big),
\qquad K_i=\frac{d_i^2}{c_i^4 e_i^2}.
\]
Here \(K_i\) is fixed by the paired amplitudes. The remaining normal test subtracts the real tests on the two lines, since the radial gives the same value on both. The equal-ratio cubic has three simple roots: it is positive at zero, negative at two, and has positive leading coefficient. These signs and the limits at both infinities locate two distinct positive roots and one negative root.

With no weak restriction the baseline and seven pure increments give rank at least \(102\). At rank \(102\) both cubics vanish. Continue the \(102\) counted representatives along the exact family. Use the cross-null slot with a simple cubic root and subtract a combination of the continued representatives to make it right-null at the base point. A smooth normal test killing the continued representatives sees a nonzero derivative in the \(c_i\) direction. This is a nonzero mixed normal Hessian with one exact-family tangent. Its two-dimensional quadratic restriction has rank two because the tangent has zero normal square. The [quadratic-strip argument](SINGLE-FREQUENCY-RANK-COUNTEREXAMPLE.md#a-quadratic-normal-obstruction-at-the-rank-102-fit) gives \(\lambda\ge 103/2\).

### A weak restriction

If a restriction is weak, the count so far is at least \(101\) before the cubic. The weak equation in the fixed-shape family is
\[
g=d_1/\ell_1-d_2/\ell_2=0
\]
for a weak \(A\) restriction, or \(g=e_1/\ell'_1-e_2/\ell'_2=0\) for a weak \(B\) restriction. Both partial derivatives in \(c_1,c_2\) are nonzero because \(d_i/c_i,c_i e_i,\ell_i,\ell'_i\) are nonzero constants. This gives a projected normal Hessian independent of the cubic test, as follows.

Work in the weak principal quotient, and restrict the same-orbit scalar square span modulo the pair space \(\mathcal T_k\) to the principal zero plane. At this weak point its image has dimension at least one. If it has dimension two or more the principal quotient count gains a rank, so the previous rank-\(102\) argument with a simple cubic applies. Suppose it has dimension one. For the weak \(A\) quotient, divide its auxiliary squares by \(\ell_1^2,\ell_2^2\) and subtract them. On the principal zero plane their difference modulo constants is \(2g h\). At the base it is in \(\mathcal T_A\), and can be cancelled there with principal input variations and a constant square. This yields a parameter representative whose scalar quotient image vanishes at the base. Along the fixed-shape exact family the principal pair space stays fixed, and the restriction of the representative's scalar quotient response has first derivative \(2\,dg\,h\). The unique restriction line at the base is generated by \((h+d_1/\ell_1)^2\) modulo radials and constants; its nonradial quadratic part makes \(h\) independent of it. A weak \(B\) restriction gives the same argument.

At the ranks under consideration, the representative can be made fully right-null by subtracting supported representatives of its base image. More precisely, its square readout perturbations can be confined to the weak quotient's lift into its own output span. Its principal perturbations are own-orbit, and its constant square uses a readout in that same lift. After scalar cancellation its remaining image is entirely on \(I\). At any rank equal to the count, the counted supported representatives span the Jacobian's \(I\)-supported cross-null image, since the off-diagonal and projected-channel counts are also attained. The correction can therefore stay on \(I\) throughout the exact family when continued by the supported representatives. A projected left-null test annihilating the base image sees the nonzero first derivative \(2\,dg\,h\). For this test one first removes the opposite mixed projection by square columns and ignores the off-diagonal mixed blocks. In the weak scalar channel the only own-output cross-null input derivatives outside the squares are principal own variations: any cross-orbit principal input would have a nonzero off-diagonal mixed projection, independently for each principal side vector. This justifies the use of the pair space and the restriction line in the normal test.

If a cubic adds a rank, at worst the Jacobian has rank \(102\), and this projected normal Hessian gives the quadratic-strip bound. It remains to consider rank \(101\), which requires both cubics to vanish. Choose a simple-root slot and let \(p=P_i(c_i)\). The gradients of \(g,p\) are independent because \(g\) depends effectively on both variables and \(p\) on just one. Choose exact-family tangent coordinates \(t_1=g,t_2=p\). Let \(U_1\) be the right-null representative of the weak scalar restriction above and \(U_2\) the simple-root cross-null representative corrected by the counted \(I\)-supported directions. The projected normal term on \((T,U_2)\) vanishes for either exact tangent \(T\), since its continued response stays in \(I\). The cubic normal test on \((T,U_2)\) is a nonzero multiple of \(dp(T)\), while the projected test on \((T,U_1)\) is a nonzero multiple of \(dg(T)\). Thus \(U_1,U_2\) and the two exact tangents are independent in the right kernel. After scaling the two normal tests, their mixed terms on this slice are
\[
t_1 z_1,\qquad t_2 z_2+(a t_1+b t_2)z_1 .
\]
Replacing \(z_2\) by \(z_2+b z_1\) and combining the residuals gives the two disjoint products \(t_1z_1,t_2z_2\).

For the analytic estimate, use \(101\) regular residuals as transverse coordinates and straighten the exact two-dimensional family on their zero level set. Restrict the remaining normal residuals to the four complexified coordinates \((t_1,t_2,z_1,z_2)\) with the chosen tangent directions. There are no pure \(t\) terms by exactness of the family. Dilate \(t\mapsto s t,\ z\mapsto s^2 z\) and divide the two residuals by \(s^3\). The local analytic limit keeps precisely the displayed mixed terms. Terms with two \(z\)'s or additional powers have higher weight, and the linear terms are zero. The limit has complex singularity exponent two. The [semicontinuity and real volume comparison](SINGLE-FREQUENCY-RANK-COUNTEREXAMPLE.md#a-four-dimensional-kernel-calculation-at-the-rank-101-fit) now give \(\lambda\ge(101+2)/2\), adding the \(101\) independent regular coordinates.

# Both-sided four–four–one fits with a principal landing

Use the [two quotient output planes](DOUBLE-COUPLED-FULL-HARMONIC-RANK.md#intersection-and-quotient-support) in the order-five, width-nine \((4,4,1)\) model. The intersection is \(I=L_A\oplus L_B\), where \(L_k=E_k\cap I\). Suppose the scalar quotient of orbit \(A\) has support two, and one auxiliary harmonic form belongs to its principal pair's mean plane. The strict bound \(\lambda\ge103/2\) holds with an opposite support-three block, a second principal landing, a [reflected opposite auxiliary pair](DOUBLE-COUPLED-SPLIT-REFLECTION.md), or nonzero offset on the second \(A\) auxiliary. The repeated opposite support-two branch is treated separately.

## Shape and rank preliminaries

After the common right rotation and per-unit normalization, write the principal forms of \(A\) as \(P=x_1+r y_1\) and \(Q=x_2-r y_2\), with zero offsets. An auxiliary in their mean plane must be on one of its two eigenlines, because its bilateral left and right vectors are collinear in these coordinates. Thus it duplicates a principal harmonic form, which we take to be \(P\). Its full form is \(P+d\) with \(d\ne0\) by square independence. Denote its readout by \(W\in I\). The other auxiliary is bilateral and nonprincipal, because it supplies the third mixed direction. Write its form as \(h+d_h\) and its readout as \(e_A\), on \(L_A\). The effective three harmonic shapes are independent, and their merged readouts are in \(E_A\) by independence of their mixed rank-one matrices. Their doubled output is nonzero on \(L_A\) and is bilateral, by the effective-triple doubled-code formula. The \(A\) fundamental is
\[
2d WP+2d_h e_A h .
\]
The two auxiliary readouts \(W,e_A\) form a basis of \(I\).

The \(B\) fundamental must have rank one on \(L_A\). This excludes a [support-four \(B\) quotient](DOUBLE-COUPLED-SUPPORT-FOUR.md#the-defect-and-the-fundamental-ranks), whose fundamental has rank at least two. If \(B\) has support two, its two auxiliary readouts are independent in \(I\), so exactly one has nonzero offset. Call that form \(p+b\), with readout on \(L_A\), and the inactive form \(q\). The active \(p\) is bilateral since \(A\) doubles are bilateral. The inactive \(q\) must also be bilateral: it alone supplies the doubled output modulo \(L_A\), which is proportional to the bilateral \(P\) by exactness.

The off-diagonal rank is at least 28 by the side-tensor calculation. Each full side span has dimension four and its quotient dimension is two, so each orbit contributes eight ranks per off-diagonal block before intersections. In \(A\) the kernel has factors \(W\otimes P_{\rm side}\) and \(e_A\otimes h_{\rm side}\). In support-two \(B\) the kernel has the two auxiliary tensors. If the auxiliary side vectors are independent, the intersection of their two block extensions consists of the factors with common output lines. This follows by expressing a tensor in the two input-side bases. If the \(B\) auxiliary vectors on that side are proportional, the \(B\) kernel is \(I\) tensored with that one side direction and the intersection is still at most two.

The scalar \(A\) quotient adds 13 cross-null ranks: nine from its clean principal pair and constant, one from the nonradial restriction of the third square, and three \(B\) mixed ranks. The square of \(P+d\) restricts to a constant on the principal zero plane. The constant channel adds 15 from its nine additive and six diagonal mixed ranks. Output square copies on \(I\) give 18 ranks.

Write \(z\) for the \(B\) fundamental proportional to the doubled function of \(A\), and \(D_A\) for the intersection of the scalar square span with zero \(B\) mixed projection. It is spanned by
\[
1,\quad P,\quad P^2,\quad Q^2,\quad (h+d_h)^2,\quad
z+\mu P+\xi h .
\]
The duplicate square difference gives \(P\) modulo constants. To obtain the last generator, take the scalar \(B\) mixed-null combination given by the foreign \(L_A\) coordinate. In support two its active offset gives a nonzero \(B\) fundamental, and in support three the same follows from the split moment. The pure part is as displayed by exactness. These six generators exhaust the scalar intersection, since the \(B\) mixed projection has rank three. Its pure \(A\) fundamental intersection is the line of \(P\).

The \(A\) auxiliary input changes add seven ranks on \(I\). On \(e_A\) the \(h+d_h\) inputs add four, since the six-form calculation on \(h=0\) forces a homogeneous kernel multiplier to be proportional to \(h\), and \(h\) is absent from the square span. On \(W\) the \(P+d\) inputs add three. Indeed, in the formal homogeneous comparison including the two radials, the restrictions of \(Q^2,h^2,z\) and the two radials on \(P=0\) are independent, by the [principal-slot restriction calculation](FOUR-FIVE-OUTPUT-STRUCTURE.md#the-doubled-line-in-e_a). Thus a homogeneous kernel multiplier must be proportional to \(P\), and the constant multiplier is free because \(P\) is already in the square span. The two output lines are independent.

These seven directions include one mixed skew on each \(A\) auxiliary line. We use the following pure projection of the two remaining directions from \(P+d\). The radial and angular multipliers \(x_1-r y_1\) and \(x_2+r y_2\) give, after removal of the symmetric mixed part, opposite doubled codes proportional to
\[
G=(1,-r^2),\qquad J=(\mathrm i,r^2\mathrm i)
\quad\text{modulo the line of }\quad
D=(E-t/r,t^2E-tr).
\]
Here \(t\) is the signed ratio of \(h\), \(E\) is its unit doubled code, and \(D\) represents \(z\). For the angular variation, its mixed cancellation uses a multiple of \(h^2-t(P^2-Q^2)/(2r)\) in the doubled projection, whose pure doubled part is \(D\). These three vectors are independent. If \(D\) were in the span of \(G,J\), its imaginary components would first force \(t^2=r^2\). Its real components are then nonzero with the same sign after dividing the second by \(r^2\), whereas \(G\) has opposite signs. Thus the duplicate's two pure images inject into the opposite fundamental quotient modulo \(z\). If \(d_h=0\), their own fundamental images also inject modulo \(P\): the two images have linear parts given by \(d\) times the two multipliers, which are independent modulo \(P\).

## The opposite support-three branch

In this case \(B\) is a supported split pair with a nonprincipal auxiliary. Its fundamental rank one forces the nonprincipal offset to vanish and the split moment lies on \(L_A\). Its doubled line is \(L_B\), so \(d_h=0\) and \(W=L_B\) in \(A\). The off-diagonal rank is 28 since in each block the two matched line factors intersect. The projected \(B\) split channel gives 15, so the projected rank is \(13+15+15=43\).

The [double-split calculation](DOUBLE-COUPLED-RANK-THREE-BOUNDS.md#two-quotient-supports-of-size-three) still supplies its supported directions when one orbit has a principal landing. In each orbit write \(J_i,\nu_i,a_i\) for the two duplicate readouts, their quotient weights, and their offsets. Normalize \(\nu_1+\nu_2=1\); in \(A\) one \(\nu_i\) is zero. In its native axes \(J_1+J_2-J_Q=-\alpha e_A\), \(a_1J_1+a_2J_2=\eta_A e_B\), and \(\sum_i a_i\nu_i=0\), with \(\alpha=t/\sigma\ne0\). The unnormalized split syzygies are \(D_i=(J_i-\nu_i J_Q)(P+a_i)Q\). Their two skew coefficients are independent at the principal landing because the coefficient with \(\nu_i=0\) spans \(e_B\), whereas their sum is \(-\alpha e_A\). Their sum is exactly \(-\alpha e_A P Q+\eta_A e_B Q\), so the [two corrected directions](DOUBLE-COUPLED-RANK-THREE-BOUNDS.md#two-more-supported-directions) have the same two tests and nonzero determinant as in the double split. In particular the homogeneous fourth-slot skew correction adds no own fundamental.

The off-diagonal, projected, and supported square ranks contribute \(28+43+18\). The four skews, the two three-dimensional pure spaces from the unoffset fourth rows, and the two corrected directions bring the count to \(101\). In the \(e_B\) output coordinate the \(B\) fundamental projection of these supported pure directions is only on \(h_B\) modulo \(P_B\), from its offset. Omit this offset and add the two \(A\) landing-slot pure directions. They inject on \(e_B\) into the \(B\) quotient modulo \(P_B\) by the \(G,J\) independence above. This gives \(102\) representatives. The omitted offset adds another rank whenever \(h_B\notin\operatorname{span}_{\mathbb R}(P_B,G,J)\).

The remaining test is the \(g_B\) equation from the [two-duplicate calculation](DOUBLE-COUPLED-RANK-THREE-BOUNDS.md#the-last-two-directions-and-the-joint-degeneracy). Indeed \(G,J\) give the kernel of \(Z_R+\sigma^2\overline Z_L\) in the inherited \(B\) coordinates; quotienting by \(P_B\) takes the imaginary part of the defect ratio. The equation is regular on the effective-triple family parametrized there by \((\alpha,\beta,x,y)\). To realize that family with the split \(B\) pair, keep its distinct nonzero offsets \(b_1,b_2\) fixed and solve \(J_1+J_2=M_B,\ b_1J_1+b_2J_2=N_B\) for the readouts using the effective sum \(M_B\) and prescribed offset moment \(N_B\). The two quotient weights stay nonzero. The other steps depend only on the two effective triples and moments, preserving the exact family. At rank \(102\), correct the \(h_B\) offset by its base image using the continued \(102\) representatives. The projected test on this right-null variation has a nonzero derivative along a transverse \(g_B\) tangent. The mixed normal Hessian and [quadratic-strip estimate](SINGLE-FREQUENCY-RANK-COUNTEREXAMPLE.md#a-quadratic-normal-obstruction-at-the-rank-102-fit) give \(\lambda\ge103/2\).

## The opposite support-two branch with both doubled ranks one

Here \(d_h=0\). The \(B\) doubled output has rank one, so its two auxiliary doubled codes are proportional or one vanishes. In normalized \(B\) principal coordinates of ratio \(\rho\), the doubled code of an auxiliary of signed ratio \(s\) and unit doubled axis \(E\) is
\[
\Psi(s,E)=\bigl(E-s/\rho,\ s^2E-s\rho\bigr).
\]
A zero code is a principal slot. For two nonzero proportional codes the right-to-left norm ratio \(|s\rho|\) gives equal absolute auxiliary ratios. If the signed ratios agree, comparison of the left code and the right code divided by \(s^2\) gives equal unit axes unless \(|s|=\rho\). In that case collinearity of the chords from the same real point \(s/\rho=\pm1\) on the unit circle also gives equal axes. If the signs are opposite, the same comparison gives opposite unit doubled axes unless \(|s|=\rho\). At that magnitude the two chords are \(E_1-1,E_2+1\), up to switching principal axes. Their arguments modulo \(\pi\) differ from the respective half-angles by \(\pi/2\) and zero. Real collinearity gives opposite doubled axes here too. Thus the alternatives are a principal slot, a repeated nonprincipal harmonic shape, and an orthogonal auxiliary pair with opposite ratios. In the last case the harmonic rank is four because the two reflected mean planes use different axes and their scaled reflections have invertible difference.

**Both principal slots.** The duplicates are on opposite native readout lines and the two nonprincipal offsets vanish. The [two shared lines with a zero offset in each orbit](DOUBLE-COUPLED-RANK-THREE-BOUNDS.md#two-shared-readout-lines-with-a-zero-offset-in-each-orbit) proof gives \(\lambda\ge103/2\).

**Reflected auxiliary pair in \(B\).** This is the [principal-landing case of the reflected-pair bound](DOUBLE-COUPLED-SPLIT-REFLECTION.md), which gives \(\operatorname{rank}J\ge103\).

**Repeated nonprincipal \(B\) auxiliaries.** The [repeated pair opposite a principal landing](DOUBLE-COUPLED-REPEAT-LANDING.md) proof gives \(\lambda\ge103/2\).

## The opposite support-two branch with \(d_h\ne0\)

If the inactive \(B\) readout is on \(W\), the [one-zero shared-line theorem](DOUBLE-COUPLED-ONE-ZERO-SHARED.md) applies. Otherwise exactly one line is shared. The off-diagonal rank is \(30\), the projected rank is \(42\), and the 18 square copies and four mixed skews on \(I\) give a baseline of \(94\). The [seven pure increments](DOUBLE-COUPLED-SPLIT-REFLECTION.md#a-support-three-split-with-a-nonzero-fourth-offset) also apply here. Their construction only uses the effective triples and the fundamental moment lines. On \(L_A\) the \(A\) fourth slot gives three pure directions and the active \(B\) radial gives a fourth. The inactive \(B\) slot gives three directions whose projection to \(W\) is injective, with pure \(B\) projection precisely on \(q\) modulo \(p\).

The \(A\) landing slot supplies its two radial and angular directions on \(W\), whose \(B\) projection is the plane of \(G,J\) modulo \(p\). At least one remains independent modulo \(q\), so the rank is at least \(102\). Both remain independent, giving rank \(103\), if \(\Delta(p)\) and \(\Delta(q)\) are independent over \(\mathbb R\) for \(\Delta(Z_L,Z_R)=Z_R+\sigma^2\overline Z_L\) in the inherited \(B\) coordinates. Here \(\Delta(p)\ne0\) by the same calculation as in the reflected branch.

Suppose the rank is exactly \(102\). Then the two landing-slot directions and three inactive-\(B\) directions have a four-dimensional sum after projection onto \(W\) modulo pure squares. Their one-dimensional relation uses a nonzero landing-slot multiplier
\[
g=u(x_1-\sigma y_1)+v(x_2+\sigma y_2).
\]
Indeed each individual plane injects on \(W\), and the \(B\) projection of the landing plane has dimension two modulo \(p\). Cancel the \(W\) response of this multiplier using the inactive \(B\) directions and square copies into \(I\). The remaining \(L_A\) response lies in the four counted pure directions on that line, since the supported pure count is exactly eight at rank \(102\). Use these to make the combined variation fully right-null.

Let the two copies of the principal form now have offsets \(a,b\), with \(b\ne0\) fixed and \(a\) varying near zero. Keep their effective sum and their offset-weighted readout sum fixed. Solving these two linear equations for the readouts gives quotient weights \(\nu_1=b/(b-a)\), \(\nu_2=-a/(b-a)\) and preserves all nonconstant coefficients. Adjust the constant neuron's readout for DC. This is an analytic exact family through the principal landing. Continue the multiplier above as input changes \(\delta p_2=g,\ \delta p_1=-\nu_2 g/\nu_1\). The projected native scalar response is, up to the common derivative factor two,
\[
\nu_2(P+b)g-\nu_2(P+a)g=-a g.
\]
All square, inactive-\(B\), and \(L_A\) corrections in the right-null variation can stay on \(I\) along the family: the harmonic shapes and the nonprincipal \(A\) readout are fixed, and all square corrections use readout directions in \(I\). Thus they contribute zero to this projected scalar response.

At rank \(102\), the square comparison in the weak scalar channel has restriction dimension exactly one on \(P=Q=0\), modulo radials and constants. If the image had dimension at least two, the clean principal pair's nine ranks, the opposite mixed rank three and these two restrictions would increase the projected count from \(13\) to at least \(14\), independently of the eight supported pure ranks. The single line is generated by the restriction of \((h+d_h)^2\), whose rank-one quadratic part is nonradial. Hence this restriction image contains no nonzero pure linear form. The two multipliers \(x_1-\sigma y_1,x_2+\sigma y_2\) restrict independently on that plane. Consequently \(g\) has a nonzero projected class at the base. More precisely, the base projected image with zero off-diagonal and opposite diagonal mixed components consists of the principal pair space and the square comparisons. Principal opposite-input variations cannot cancel their off-diagonal images in the scalar channel, since the two original principal side vectors are independent; all other unit readouts except these principals project to zero there. The derivative \(-g\) is outside this image. It is the mixed normal Hessian of the split-offset tangent and the constructed right-null variation. The [quadratic-strip estimate](SINGLE-FREQUENCY-RANK-COUNTEREXAMPLE.md#a-quadratic-normal-obstruction-at-the-rank-102-fit) yields \(\lambda\ge103/2\).

### Scalar restriction details

Now the \(B\) doubled rank is two, so neither auxiliary is a principal slot and they are not repeated. Keep the active and inactive \(B\) forms \(p+b,q\) and let \(U\) denote the inactive readout, with nonzero coordinate on \(W\) in the basis \((e_A,W)\). In fact \(q\) is nonprincipal. If it were on a principal axis, the active \(p\) would be the only off-principal mixed term, on \(L_A\), contrary to the \(B\) mixed target in \(E_B\). The \(B\) projected quotient gives 14: its pair gives nine, \(q^2\) adds one nonradial quadratic restriction and \((p+b)^2\) adds a linear restriction, and the \(A\) mixed rank is three. Counting only the off-diagonal lower bound 28 and adding both \(B\) skew directions gives
\[
28+42+18+7+2=97.
\]

First add a pure direction from the inactive \(q\) on \(U\). The scalar comparison \(D_B\) for zero \(A\) mixed part is generated by
\[
1,\quad P,\quad P_B^2,\quad Q_B^2,\quad (p+b)^2,\quad q^2 .
\]
Here \(P\) is a pure \(A\) fundamental, and hence a homogeneous \(B\) double function. It is proportional to the \(q\)-contribution \(\Psi(q)\), since the only \(B\) doubled component on \(W\) comes from \(q\) and cancels the \(A\) fundamental there.
In the \(q\)-input kernel the constant multiplier must vanish because the only scalar linear direction in \(D_B\) is \(p\). Of the at most seven homogeneous comparison forms including radials, the restrictions of \(P_B^2,Q_B^2,P\) and the two radials are independent on \(q=0\), by the effective \(q\)-triple six-form calculation. Thus the homogeneous kernel has dimension at most two and the input adds at least three ranks. After removing the skew, there are at least two pure directions on \(U\). Their own \(B\) fundamental modulo \(p\) is contained in the line of \(q\). In the \(W\) coordinate the two \(A\) duplicate pure directions inject to \(B\) fundamentals modulo \(p\), by the radial and angular calculation. At most one of the new \(q\) directions can have its \(W\) component in that prior span. At least one adds a rank.

There is a second direction on \(e_A\) from the active \(B\) radial. Its own \(B\) linear part is a nonzero scalar times \(p_L-p_R\), a same-axis contrast modulo \(p\). The prior \(A\) supported pure image on \(e_A\) is from the \(h+d_h\) input changes. Modulo \(p\), its opposite fundamental projection is the derivative of the \(A\) doubled codes of \(h\) in its ratio and angle, after the principal trace subtraction. Indeed a zero-skew variation of \(h\) is a scaling, ratio or angle change; scaling has zero opposite quotient, and subtracting the effective triple's mixed matrices to cancel the symmetric mixed part performs the same trace subtraction modulo the established doubled line \(p\). In this quotient the transverse components are proportional to the two imaginary logarithmic derivatives of the doubled codes \(L=E-t/r\), \(R=t^2E-tr\) of \(h\), relative to the matched \(p\) axes. These satisfy
\[
\operatorname{Im}(dL/L)=
\frac{\sin 2\theta}{r|L|^2}\,dt+
\frac{2(1-(t/r)\cos 2\theta)}{|L|^2}\,d\theta,\qquad
\operatorname{Im}(dR/R)=2\,d\theta-\operatorname{Im}(dL/L).
\]
Their coefficient map is invertible since \(\sin 2\theta\ne0\).
Thus the opposite \(B\) projection of that \(A\) input subspace has no nonzero same-axis-only direction modulo \(p\). The active \(B\) radial cannot be absorbed by it. This radial, supported on \(e_A\), also cannot cancel the already detected new \(W\) component from \(q\). These two pure increments give the partial bound \(\operatorname{rank}J\ge99\).

### Exact six-restriction check for the extra inactive-input rank

In the full harmonic rank case one can also obtain both pure
increments from the \(q\) input on a particular subcase, using
a sixth independent restriction. Suppose the inactive ratio
\(t=\pm r\) has principal magnitude \(r=\rho\), the active
ratio \(k\) satisfies \(k^2\ne r^2\), and the active and
inactive left axes are neither parallel nor orthogonal.
On \(q=0\), use the usual transverse coordinates \(X,Y,y\)
in the inactive direction, with \(c,d_0\) its left axis
cosine and sine and \(\ell,m_0\) the cosine and sine of the
relative active axis. The comparison forms are
\[
\begin{aligned}
P_B&=(r-t)c y-d_0(X+rY),&
Q_B&=-(r+t)d_0 y+c(X-rY),\\
M&=-t y^2-XY,& U&=X^2+t^2y^2,\qquad V=Y^2+y^2,\\
p_0&=m_0(X+kY)+(k-t)\ell y .
\end{aligned}
\]
The \(P\)-code of the opposite fundamental replaces \(M\)
modulo the other comparison forms. For columns
\((P_B^2,Q_B^2,M,U,V,p_0^2)\), take monomial rows
\((X^2,Y^2,y^2,XY,Xy,Yy)\). The exact coefficient
determinants are
\[
\begin{cases}
 32c d_0^3\ell m_0 r^3(k^2-r^2),&t=r,\\
-32c^3d_0\ell m_0 r^3(k^2-r^2),&t=-r .
\end{cases}
\]
They are nonzero. The homogeneous kernel of the inactive
input is then at most one-dimensional, so its pure image
after removing skew has dimension at least three, of which
at most one lies in the prior supported span by the same
\(W\)-component test. This supplies both pure increments
directly. The general proof above uses the active radial
when only the five-restriction lower bound is available.

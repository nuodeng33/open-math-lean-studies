# An effective triple opposite a reflected auxiliary pair

Consider a both-sided order-five width-nine exact fit with occupancy \((4,4,1)\), using the [two output quotient channels](DOUBLE-COUPLED-FULL-HARMONIC-RANK.md#intersection-and-quotient-support). Suppose orbit \(A\) has quotient support three, or has quotient support two and a principal landing. Suppose the two \(B\) auxiliary harmonics are an orthogonal pair with equal absolute and opposite signed ratios, in its principal frame. Then \(\operatorname{rank}J\ge103\).

The \(A\) shapes in either case are \(P+a,P+b,Q,h\), after showing below that the nonprincipal \(h\) has zero offset. Here \(P=x_1+\sigma y_1,\ Q=x_2-\sigma y_2\), and the harmonic axis of \(h\) is nonprincipal. In the support-three case both split offsets are nonzero. In the principal-landing case just one is nonzero and its duplicate has zero scalar quotient readout. The \(A\) doubles have rank one on the native line \(L_A\). This follows by merging the two copies of the homogeneous \(P\), since the three effective mixed matrices are independent and their readouts lie in \(E_A\). The \(A\) doubled coefficient pair is nonzero by the nonprincipal bilateral \(h\). Its readout \(e_A\) spans \(L_A\).

Consequently \(B\) has exactly one active auxiliary offset, and its readout is on \(L_A\). Write its two auxiliary forms as \(p+d,q\) with readouts \(V_p,V_q\). In principal coordinates their doubled code pairs after trace removal are \(\Psi\) and \(-\Psi\) by orthogonality and opposite ratios. They are nonzero, since simultaneous principal axes would make the mixed rank at most two. The \(B\) doubles consequently lie on the line of \(V_p-V_q\). The same difference is on the native \(L_B\) by the off-principal mixed coefficient of \(B\). Thus \(V_q\) has nonzero components on each of \(L_A,L_B\). The offset moment of the two copies of \(P\) and the offset contribution of \(h\) live on independent output lines if the \(h\) offset is nonzero. For support three this is the moment independence in the [split shape reduction](DOUBLE-COUPLED-RANK-THREE-BOUNDS.md#shape-restrictions-at-rank-three); for a principal landing it follows from independence of the two auxiliary readouts. Since the \(A\) fundamental cancels the rank-one \(B\) doubles, the \(h\) offset is zero and the \(P\) offset moment spans \(L_B\).

## Mixed and projected ranks

On either fixed input side the scalar tensor span from each orbit has dimension four. The \(A\) kernel after projecting the output along \(I\) has the two simple tensors on \(L_B\otimes P_{\rm side}\) and \(L_A\otimes h_{\rm side}\). In \(B\) the corresponding kernel uses \(V_p\otimes p_{\rm side}\) and \(V_q\otimes q_{\rm side}\). The two side vectors within either kernel are independent. Only \(L_A\) is shared, so the extended tensor spaces intersect in dimension one in each off-diagonal block. The off-diagonal rank is \(2(8+8-1)=30\).

The scalar principal quotient for \(A\) gives \(15\) cross-null ranks in the support-three case, or \(13\) in the principal-landing case. The [split count](DOUBLE-COUPLED-RANK-THREE-BOUNDS.md#the-first-101-ranks) is eleven within the pair sector, one restriction from the \(h\) square and three opposite diagonal mixed ranks. With a principal landing the clean principal pair and available constant give nine, while the \(h\) square and opposite mixed ranks give the same increments. The \(B\) quotient gives \(14\): nine from the clean principal pair and constant, two from the auxiliary square restrictions, three from opposite diagonal mixed ranks. Both auxiliary restrictions have independent homogeneous parts because the reflected and principal mean planes are complementary. The nonzero \(p\) offset gives a linear part separating its square from the inactive \(q\) square, whose rank-one restricted quadratic part is nonradial. The constant channel contributes \(15\), and the squares give \(18\) on \(I\). The two supported mixed skews on either orbit give four further ranks. In the split case use the two split-slot and \(Q\) syzygies; in the landing case use the two auxiliary input slots. The total is \(96\) in the split case and \(94\) in the principal-landing case.

The pure part of the scalar square span is precisely \(\operatorname{span}(1,P,p)\). The difference of the two duplicate squares gives \(P\) modulo constants. The \(B\) mixed-null combination in the foreign \(L_A\) readout coordinate supplies \(p\) modulo \(P\) and constants, by the active offset of \(p\) and cancellation of the doubled term in the opposite orbit. These pure directions exhaust the nine-square span's mixed kernel since the two diagonal mixed projections together have rank six.

## Supported pure ranks

On \(e_A\), the \(A\) auxiliary \(h\) gives three pure directions beyond skew. Its offset supplies \(h\) modulo \(P\); its homogeneous ratio and angle variations give the two opposite doubled tangents modulo \(p\), after symmetric mixed cancellation. In \(A\)'s local frame, with ratio \(t\) and nonprincipal angle \(\theta\), the doubled pair is
\[
L=e^{2\mathrm i\theta}-t/\sigma,\qquad
R=t^2e^{2\mathrm i\theta}-t\sigma
  =-t\sigma e^{2\mathrm i\theta}\overline L.
\]
The corrected homogeneous variations differentiate this pair modulo its scalar line. Indeed canceling its symmetric mixed part with the three homogeneous effective squares differentiates the principal trace subtraction or adds a multiple of the original doubled line. The relative transverse phase variations obey
\[
\operatorname{Im}(dL/L)
 =\frac{\sin(2\theta)}{\sigma|L|^2}\,dt+
   \frac{2(1-(t/\sigma)\cos(2\theta))}{|L|^2}\,d\theta,\qquad
\operatorname{Im}(dR/R)=2\,d\theta-\operatorname{Im}(dL/L).
\]
Their two-dimensional phase projection is invertible because \(\sin(2\theta)\ne0\). In particular this tangent plane in the \(B\) quotient contains no nonzero pure same-axis imbalance of \(p\).

On \(V_q\), the inactive \(B\) auxiliary supplies three further pure directions. Its offset gives \(q\) modulo \(p\) in \(B\). Its zero-skew angular and ratio variations give two pure directions in \(A\) modulo \(P\), using symmetric mixed corrections with the homogeneous effective triple made from the principal pair and \(q\). The individual doubled coefficient of \(q\) is proportional to \(P\). Differentiating this coefficient modulo its line gives independent changes by the log side-norm ratio and phase sum, \(ds/s\) and \(2\,d\varphi\) for the ratio and angle of \(q\). The reverse alias only conjugates both phases. There is no own \(B\) fundamental because \(q\) is homogeneous and these mixed corrections use only homogeneous squares in \(B\). The three directions project injectively on the \(L_B\) output coordinate since the \(L_B\) component of \(V_q\) is nonzero. Thus they are independent of the three \(A\) directions.

The active \(B\) radial variation on \(e_A\), obtained by changing its form on its own left-right lines with opposite signs, has a nonzero same-axis imbalance in the \(B\) fundamental quotient modulo \(p\). Its mixed part is zero. It is independent of the preceding \(A\) auxiliary variations by their transverse phase test. A combination of the inactive \(B\) directions giving an \(e_A\)-only response would have to be zero by their \(L_B\) injectivity, so this gives a seventh rank. The support-three count is \(96+7=103\).

In the principal-landing case, the duplicate \(P+b\) lies on \(L_B\). Its radial and angular directions, after skew and symmetric mixed cancellation, project in \(B\) to the doubled plane spanned by \(G=(1,-\sigma^2),\ J=(\mathrm i,\mathrm i\sigma^2)\) modulo \(p\), as in the [principal-slot calculation](DOUBLE-COUPLED-PRINCIPAL-LANDING.md#shape-and-rank-preliminaries). On the \(L_B\) output coordinate, the preceding directions have \(B\) projection only on \(q\) modulo \(p\). In the inherited \(B\) coordinates the code of \(p\) is proportional to \((L,R)\), and the code of \(q\) is proportional to \((\mathrm iL,-\mathrm iR)\), since their axes are orthogonal and their ratios opposite. The real-linear defect
\[
\Delta(z_L,z_R)=z_R+\sigma^2\overline{z_L}
\]
annihilates \(G,J\). It does not annihilate \(p\), since \(R+\sigma^2\overline L\ne0\) for a nonprincipal axis. In fact equality would give \((t/\sigma)e^{2\mathrm i\theta}=1\). The defect on \(q\) is a nonzero real multiple of \(-\mathrm i\Delta(p)\). Thus \(\operatorname{span}_{\mathbb R}(p,q)\) does not meet \(\operatorname{span}_{\mathbb R}(G,J)\). Both landing-slot directions are independent of the preceding seven. The count is \(94+7+2=103\).

## A support-three split with a nonzero fourth offset

Now suppose \(A\) has support three with nonzero fourth offset \(f\), and \(B\) has support two. Then \(\lambda\ge103/2\), without assuming a reflected pair. Use \(P+a,P+b,Q,h+f\) in \(A\) and write \(W\) for its split moment line, independent of the fourth readout line \(L_A\). Its doubled output still has rank one on \(L_A\); its fundamental rank is now two. The \(B\) auxiliary mean output has rank one on \(L_A\) while its doubled output has rank two. This forces \(B\)'s auxiliaries to be nonrepeated, with no principal landing, and precisely one active offset. An active \(B\) form \(p+d\) is bilateral because it cancels the bilateral \(A\) double. An inactive \(q\) must be bilateral too, since its double cancels the bilateral \(P\) term in the \(W\) direction. Explicitly, \(B\)'s auxiliary readouts lie on \(L_A\) and on a line \(U\) with nonzero \(W\) coordinate, respectively, so the \(W\) pure equation isolates \(q\). The inactive \(q\) is nonprincipal: if axial, the active slot alone would have to supply the native off-principal mixed term, but its readout is on \(L_A\), not \(L_B\).

If \(U\ne W\) and the two \(B\) auxiliary axes are independent, the mixed and projected count is \(96\) as above, with the only shared tensor readout line on \(L_A\). The \(A\) fourth square still gives a nonradial restriction and the \(B\) active and inactive squares separate a nonzero linear and a nonradial quadratic restriction. The pure square space is generated by \(1,P,p+\gamma h\) for a real \(\gamma\). The duplicate difference gives \(P\) modulo constants; the \(B\) mixed-null combination in the foreign \(L_A\) coordinate gives \(p\) plus an \(A\) fundamental combination of \(P,h\). The \(A\) fourth offset supplies \(h\) independently of these squares. On \(L_A\), the combination \(p+\gamma h\) and that offset together allow pure tests modulo \(p,h\). For an \(L_A\)-free output coordinate only the square directions are available. There the projection to \(B\) modulo \(p\) detects \(q\), and a pure \(A\) tangent can be in the square span only if it is proportional to \(P\).

Thus the same three \(A\) fourth-slot variations, three inactive \(B\) variations, and active \(B\) radial give seven ranks. The inactive corrections use the three homogeneous effective squares made from its principal pair and \(q\). They have pure \(A\) projections modulo \(P\) of dimension two, and the \(q\) offset adds one by its \(B\) projection modulo \(p\). On \(L_A\), the \(A\) fourth angle and ratio project to the two independent transverse \(B\) phases, so the active \(B\) radial with a pure same-axis imbalance is independent. This yields rank \(103\).

If \(U=W\), the off-diagonal rank is \(28\) and the same seven pure ranks give \(101\). The corrected \(A\) split sum from the [two-support-three count](DOUBLE-COUPLED-RANK-THREE-BOUNDS.md#two-more-supported-directions) adds a direction on \(W\) whose only \(W\) component is a nonzero \(Q\) direction in the \(A\) fundamentals modulo \(P\). Its skew and symmetric corrections stay on \(L_A\); the offset \(f\) may add leakage on \(L_A\) only. On \(W\), the two inactive tangents have independent side-norm ratio and phase-sum coordinates relative to \(P\), whereas \(Q\) has zero in both. The offset of \(q\) has a distinct \(B\) quotient projection. The four pure directions now used with \(W\) components are injective on \(W\). This gives \(102\).

### Two shared lines with independent opposite axes

The doubled \(A\) response on \(L_A\) matches \(p\), and the doubled \(B\) response on that line matches \(h\). The doubled inactive \(q\) on \(W\) matches \(P\). These are linewise statements and hold for any direction of \(W\) in \(I\). In the \(B\) principal frame let \(y,z\) be the angles of \(p,q\), and \(s,k\) their signed ratios. Use \(x,t\) for the angle and ratio of \(h\) in \(A\)'s frame. The three side-norm equations give
\[
|s|=\sigma|t|,\qquad |t|=\tau|s|,\qquad
\sigma=\tau|k|.
\]
Thus \(\sigma\tau=1\) and \(|k|=\sigma^2\).

Write \(L_j,R_j\) for the \(B\) doubled codes after trace subtraction for \(j=p,q\). In \(A\) coordinates normalized by the \(q\)-to-\(P\) match, the doubled \(p\) codes are \(X=\overline{L_p/L_q}\), \(Y=\sigma\overline{R_p/R_q}\). The \(p\)-to-\(h\) match yields \(X=K e^{\mathrm i x}\), \(Y=t X\) for a real \(K\ne0\). The general doubled identities imply
\[
Y=\sigma(s/k)e^{-2\mathrm i(y-z)}\overline X.
\]
Put \(\alpha=t/\sigma\), \(\beta=s/\tau\), \(\gamma=k/\tau\). It follows that \(\delta=(s/k)/\alpha\in\{1,-1\}\) and \(e^{2\mathrm i(x+y-z)}=\delta\). In particular \(x=z-y\) modulo \(\pi\) for \(\delta=1\), and \(x=z-y+\pi/2\) modulo \(\pi\) for \(\delta=-1\).

Vary the active \(B\) angle by \(dy=1\), with ratio increment \(ds/s=w\). Subtract the \(A\) fourth-slot direction with
\[
dx=-1,\qquad dt/t=u=\frac{1-\alpha^2}{\alpha\sin(2x)},
\qquad w=-u .
\]
The \(B\) fundamental responses agree modulo \(p\). Indeed the own \(B\) relative code increments are \(\mathrm i,\mathrm i+w\), and the opposite \(A\) doubled increments have phase sum \(2\,dx\), left phase \(-1\) by the formula above, and log side-norm increment \(u\). The exact response on \(L_A\) gives these latter increments the negative of the former scale. The symmetric mixed correction for the \(p\) variation can use the homogeneous \(B\) principals and \(q^2\), because \(q\) is nonprincipal. It changes the opposite pure variation only by a multiple of \(P\) after the trace subtraction. The common \(p\) response is absorbed by the square directions and the \(h\) offset on \(L_A\).

For a code increment in \(A\) use its two components relative to the matched \(h\) codes, and let \(D\) be the real right component minus the real left component, while \(\Sigma\) is the sum of their imaginary components. With \(u_p=dX/X\), the \(B\) contribution relative to \(h\) and divided by \(2f\) is \((-u_p,-w-\overline{u_p}+2\mathrm i)\). The own \(A\) contribution being subtracted is \((-\mathrm i,u-\mathrm i)\) in the same units. Thus the remainder has
\[
D=0,\qquad \Sigma=4 .
\]
The real \(h\) line has both tests zero. The relative codes of \(P\) are \(e^{-\mathrm i x},\alpha^{-1}e^{-\mathrm i x}\), so \(D(P)=(\alpha^{-1}-1)\cos x\) and \(\Sigma(P)=-(1+\alpha^{-1})\sin x\). If \(\alpha\ne1\), the remainder cannot be on the line of \(P\) modulo \(h\). The counted \(W\) directions are injective there, and the counted \(L_A\) directions with zero \(B\) quotient contribute only \(h\) modulo pure squares. This proves rank \(103\) when \(\alpha\ne1\).

At \(\alpha=1\) the test \(D-D(P)\Sigma/\Sigma(P)\) is well-defined and smooth in a neighborhood and kills \(P,h\). Its value on the remainder is \(-4 D(P)/\Sigma(P)\), with a simple zero in \(\alpha\) at one for fixed nonprincipal \(x\). An exact \(\alpha\)-changing family through any such point is obtained as follows. The condition \(X\in\mathbb R e^{\mathrm i x}\), together with the relation fixing \(x+y-z\), says that
\[
\big((1-\beta)\cos y,(1+\beta)\sin y\big),\qquad
\big((1-\gamma)\cos z,(1+\gamma)\sin z\big)
\]
are collinear for \(\delta=1\) and perpendicular for \(\delta=-1\). Hold \(y,z\) fixed and denote the resulting determinant or dot product by \(F(\beta,\gamma)\). At \(\alpha=1\) one has \(\beta=\delta\gamma\). For \(\delta=1\) the determinant then contains the factors \(1-\gamma^2\) and \(\sin(y-z)\); for \(\delta=-1\) the dot product contains \(1-\gamma^2\) and \(\cos(y-z)\). The other factor is nonzero by the nonprincipal \(x\) relation. Thus \(|\gamma|=1\). The derivative of the determinant along \((1,1)\) is, up to sign, \(2\sin(y-z)\) at \(\beta=\gamma=\pm1\). The derivative of the dot product along \((1,-1)\) is, up to sign, \(2\cos(y-z)\) at \(\beta=-\gamma=\pm1\). These are the respective directions preserving \(\alpha\) to first order. Hence \(F=0\) is a smooth curve on which \(\alpha=\delta\beta/\gamma\) varies with nonzero derivative at the base. The argument includes an axial \(p\).

On this curve set \(\sigma=|\gamma|^{1/3}\), \(\tau=1/\sigma\), \(s=\beta\tau\), \(k=\gamma\tau\), \(t=\alpha\sigma\), and retain the fixed \(x,y,z\). The relative doubled matches above then hold. On each input side the two physical phase equations for the \(A\) fourth double to \(B\) active fundamental and \(B\) inactive double to \(A\) principal fundamental have phase matrix with rows \((2,-1),(1,2)\). Their nonzero matches and real signs therefore continue analytically, and the remaining linewise phase match follows from the same relative doubled identities. Determine the effective \(A\) triple readouts from the mixed equations. Keep \(V_p\) on \(L_A\) at a nonzero scalar multiple of the fourth readout. The \(B\) off-principal mixed equation determines \(V_q\), since the coefficient \(k\sin(2z)\) is nonzero. The diagonal equations determine the two principal readouts. The line \(W\) is the line of \(V_q\), which stays independent of \(L_A\). The two reverse pure matches prescribe the \(A\) split moment on \(W\) and the fourth offset on \(L_A\); the forward match prescribes the active \(B\) offset. Reconstruct the two split readouts from their effective sum and prescribed moment using their fixed distinct offsets. The constant column compensates DC. These steps preserve exactness throughout the neighborhood.

If the rank is \(102\), continue the counted representatives along this family, eliminating the mixed and projected channels and then the supported squares, skews, and injective \(W\) projection. The remaining \(L_A\) directions span the \(B\) quotient plus the \(h\) offset, so the moving normal test kills all counted representatives. Subtract the base image of the corrected angular variation using those representatives to make it right-null. Its tested derivative along the exact \(\alpha\) curve is nonzero. The mixed normal Hessian and the [quadratic-strip estimate](SINGLE-FREQUENCY-RANK-COUNTEREXAMPLE.md#a-quadratic-normal-obstruction-at-the-rank-102-fit) give \(\lambda\ge103/2\).

### Parallel opposite auxiliary axes

Suppose \(p,q\) have parallel side axes. They have different signed ratios \(s,r\) and can be oriented and rescaled to have the same unit left code \(b=e^{\mathrm i y}\) in the \(B\) principal frame. Both are nonprincipal because \(q\) is. The scalar shape calculation below gives a nonzero \(P\) component in the active \(p\) double. It follows that \(U\ne W\), since otherwise the active \(p\) double on \(L_A\) would match only \(h\).

The \(B\) projection kernel on either input side is now \(I\otimes\mathbb R b_{\rm side}\). The \(A\) kernel has one independent simple tensor on each of \(W,L_A\), so the off-diagonal intersections each have dimension two. The rank is \(28\). The projected ranks and pure comparisons used above are unchanged. The seven pure increments give \(101\), and the corrected split sum adds one more. Its \(W\) image is a multiple of \(Q\) in the \(A\) fundamentals. The \(B\) inactive shape changes are a two-dimensional tangent on \(U\) whose \(W\) projections, modulo \(P\), are independent under the side-norm and phase-sum tests. Both tests vanish on \(Q\), making the split sum independent. The resulting four \(W\)-projecting pure directions are independent on \(W\), leaving only the four counted \(L_A\) directions when testing pure values on \(L_A\).

Put \(E=b^2\), and write \(\Psi_j=(L_j,R_j)\) for the trace-corrected \(B\) doubles at ratio \(j=s,r\). The same physical phases of the doubled \(q\) term determine both principal codes of \(P\) in orbit \(A\). Normalizing the reverse alias by this matching makes the \(p\) doubles take \(A\)-frame codes
\[
X=\overline{L_s/L_r},\qquad Y=\sigma\overline{R_s/R_r}.
\]
In this normalization the \(q\) double is \(P=(1,\sigma)\), and the exact \(L_A\) forward and reverse equations imply
\[
X=A_0+K a,\qquad Y=\sigma A_0+K t a,\qquad a=e^{\mathrm i x},
\]
with \(A_0,K\) real and \(K\ne0\). The axis \(x\) is nonprincipal. The doubled formula gives \(Y=\sigma(s/r)\overline X\), hence \(t=-\sigma s/r\) by imaginary parts. The side-norm identities in the two other matched equations are \(|s|=\sigma |t|\) and \(\sigma=\tau|r|\), so \(|r|=\sigma^2\), \(\tau=1/\sigma\). The real parts give \((\sigma+t)A_0=-2Kt\cos x\). In particular \(A_0\ne0\), \(\alpha=t/\sigma\ne-1\), and
\[
\frac{\operatorname{Re}X}{K}=\cos x\frac{1-\alpha}{1+\alpha}.
\]

Now vary the active \(B\) angle by \(dy_s=1\) and its ratio by \(ds/s=w\), holding \(q\) fixed. Take the \(A\) fourth angle change \(dx=-1\) and ratio change \(dt/t=u\), where
\[
u=\frac{1-\alpha^2}{\alpha\sin(2x)},\qquad w=-u.
\]
These changes have matching \(B\) fundamental responses modulo \(p\). To see this, the own \(B\) relative code change is \((\mathrm i,\mathrm i+w)\), times twice its active moment. The opposite \(A\) relative code change is multiplied by the negative of that same factor. Its relative phase sum is \(2\,dx\), its log side-norm ratio is \(u\), and the formula for \(\operatorname{Im}(dL/L)\) above gives \(-1\) at the chosen \(u,dx\). Thus their difference is a real multiple of \(p\). The \(B\) angular and ratio response can be corrected for symmetric mixed terms using the homogeneous \(B\) principal pair and \(q^2\). The latter contributes only the \(P\) line to the \(A\) double, since \(q\) and \(p\) have the same base axis and their mixed changes are taken to have zero skew.

On the opposite quotient test \(\operatorname{Im}(Z_R-t Z_L)\) in the \(A\) principal frame. It kills both \(P,h\). In the general \(p\) variation with \(q\) fixed one has
\[
Y=\sigma(s/r)e^{-2\mathrm i(y_s-y)}\overline X,\qquad
dY=-t(w\overline X+\overline{dX}-2\mathrm i\overline X)
\]
at the common-axis base. Thus \(\operatorname{Im}(dY-t\,dX)=twK\sin x+2t\operatorname{Re}X\). The \(B\) doubled response on \(L_A\) has coefficient \(-2f/K\) in the \(X,Y\) normalization, by matching its \(h\) component. The subtracted own \(A\) shape derivative contributes \(-2f\,dt\sin x\) in the same test. Since \(w=-u\) and \(dt=tu\), the value on the combined direction is
\[
-4f t\,\frac{\operatorname{Re}X}{K}.
\]
It is independent of the previous \(L_A\) directions: their \(B\) quotient is injective except for the \(h\) offset, which the test kills, and the new response has zero \(B\) quotient. Thus the rank is \(103\) unless \(\alpha=1\).

At \(\alpha=1\) one has \(s=-r\) and \(\operatorname{Re}X=0\). The real part of \((\bar E+r/\tau)/(\bar E-r/\tau)\) vanishes only at \(|r|=\tau\), so \(\sigma=\tau=1\) and \(r=\pm1\). There is an analytic exact shape family with \(\alpha\) varying near one, \(E,r\) fixed and \(s=-\alpha r\). Indeed with \(C=r/(\bar E-r)\) one has \(\operatorname{Re}C=-1/2\) and \(X=1+(1+\alpha)C\). Take \(A_0=-\alpha\) and \(K a=(1+\alpha)(1/2+\mathrm i\operatorname{Im}C)\), keeping the oriented axis \(a\) fixed up to its original real scale sign. The displayed exact shape decompositions hold for both sides with \(t=\alpha\). Solve the physical phase equations \(A\) fourth double to \(B\) active fundamental and \(B\) inactive double to \(A\) principal fundamental. On each input side the phase matrix has rows \((2,-1),(1,2)\), so the phases and real amplitude choices extend analytically. Determine the effective \(A\) triple readouts from the mixed equations. Assign \(V_p\) to \(L_A\); the \(B\) nonprincipal mixed equation determines \(sV_p+rV_q\) and hence \(V_q\), and its diagonal equations determine the principal readouts. The two \(A\) fundamental moments are obtained by expanding the \(B\) doubled response in \(P,h\): the \(P\) moment is a nonzero multiple of \(V_q+A_0V_p\) and the \(h\) moment is a nonzero multiple of \(KV_p\). Solve for the two split readouts using their prescribed sum and \(P\) moment with fixed distinct offsets; the \(h\) moment determines \(f\) and the forward equation determines the active \(B\) offset. The constant column compensates DC. This realizes the exact family.

Along this family the displayed normal test has a simple zero at \(\alpha=1\). If the rank is \(102\), continue the counted representatives and subtract the base image of the corrected angular variation to make it right-null. The moving test annihilates the continued representatives and has a nonzero derivative on that right-null variation along the exact tangent. The resulting mixed normal Hessian gives \(\lambda\ge103/2\) by the quadratic-strip estimate.

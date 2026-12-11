# Repeated auxiliary harmonics opposite a reflected pair

In a both-sided $(4,4,1)$ exact fit at $p=5,H=9$, suppose both scalar quotients have support two, orbit $A$ has repeated auxiliary harmonics and orbit $B$ has a reflected auxiliary pair. Then $\operatorname{rank}J\ge103$ and $\lambda\ge103/2$.

Use the [principal and auxiliary output description](DOUBLE-COUPLED-FULL-HARMONIC-RANK.md#intersection-and-quotient-support). The repeated forms are $h+d_1,h+d_2$ with independent readouts $V_1,V_2$. Their common harmonic form is bilateral and off the principal axes, since it supplies the third mixed direction. The vectors $U=V_1+V_2$ and $W=d_1V_1+d_2V_2$ form a basis of $I$ since $d_1\ne d_2$ by square independence. The merged readout $U$ spans the native line $L_A$. The $A$ fundamental is $2Wh$, and its doubled term is supported on $U$.

Write $p,q$ for the orthogonal reflected $B$ auxiliaries, with opposite signed ratios of equal magnitude and readouts $V_p,V_q$. Their doubled pairs are opposite. Because the $A$ doubled term is supported on $U$, exactly one $B$ offset is nonzero, say $e$ on $p$. Exactness gives $V_p=\zeta U$, $V_p-V_q=\nu W$, with $\zeta\nu\ne0$. Put $\eta_B=\zeta e$. The pure square span is $1,h,p$ by the two mixed-null combinations and the square dimension nine with six mixed ranks.

## First 93 ranks

In each off-diagonal block each orbit supplies eight dimensions. The $A$ side kernel over $I$ is $I\otimes h_{\rm side}$ and the $B$ kernel is spanned by its two auxiliary tensors with independent side directions. Hence each off-diagonal intersection has dimension two and the total off-diagonal rank is 28.

Each scalar orbit quotient gives 14 ranks. The principal pair and constant give nine and the opposite mixed span gives three. On the principal zero plane the $A$ repeated squares give a nonradial quadratic and a linear term since their offsets differ. The inactive $B$ square gives the quadratic and the active square provides the linear term. The reflected auxiliary plane of $B$ is complementary to the principal reflection plane, so both auxiliary restrictions are nonzero. The constant quotient gives 15 ranks, the square copies on $I$ add 18, and each orbit gives two supported skews from its independent auxiliary readouts. The sum is $28+14+14+15+18+4=93$.

## Pure variations

Project pure fundamentals modulo $h$ in $A$ and modulo $p$ in $B$. For a bilateral auxiliary with signed ratio $t$ and axis $\theta$ in a principal frame of ratio $r$, its trace-corrected doubled pair is
$$
\Psi_r(t,\theta)=(L,R)=(E-t/r,t^2E-tr),\qquad E=e^{2i\theta}.
$$
For a perturbation at a nonzero bilateral pair, let $D$ be right minus left real relative coefficient and let $\Sigma$ sum the two imaginary relative coefficients. Both vanish on the base line. The opposite fundamental after a zero-skew shape variation and symmetric mixed cancellation is the derivative of $\Psi_r$ modulo the matched line. The square corrections contribute only their principal trace terms in this quotient. Since $R=-trE\overline L$, the local doubled derivatives are $D=dt/t$ and $\Sigma=2d\theta$.

The $A$ repeated shape variations give four directions independent by their $B$ projection. On each readout they give the same input tangent plane $T$ and span $I\otimes T$. The $A$ principal radial is pure $B$ on $U$ with doubled pair $(1,-r^2)$. Put $\alpha=t/r$ and $s=\sin(2\theta)$. The radial has $\Sigma=0$, $D=1/\alpha$ and left phase $-s/|L|^2$ by $-r^2/R=1/\alpha+1/\overline L$. The tangent with the same $\Sigma,D$ has $dt=r$ and left phase $s/|L|^2$. As $s\ne0$, the radial supplies the full third $B$ direction on $U$. The five vectors inject into the $B$ quotient, with only $T$ on $W$.

The inactive $B$ offset adds one rank because its $W$ component has input $q$ modulo $p$, with $D=\Sigma=0$ but nonzero class, and is outside $T$. The inactive $B$ ratio and angle variations add two pure $A$ ranks on $V_q$, independently by $D,\Sigma$. The six previous pure ranks inject into the $B$ quotient. The $B$ principal radial gives pure $A$ on $W$, with nonzero $D$ and zero $\Sigma$ relative to $h$. Its readout is independent of $V_q$. The rank is at least 102.

## Last pure direction

Vary the active $B$ angle at fixed signed ratio. Its own $B$ fundamental is on $U$. Match it using a common homogeneous variation of both repeated $A$ shapes and the $A$ principal radial, which together fill the $B$ quotient on $U$. Exactness in physical codes is $\Psi_A=-4\eta_B p$. The $A$ opposite variation has phase sum $-4\eta_B d\theta_A$ in its $B$ coefficient, while the $B$ angle has $4\eta_B d\theta_B$. The $A$ radial has zero phase sum, so matching gives $d\theta_A=-d\theta_B$. The common $A$ shape variation also supplies its own term $2W\,\delta h$.

The reflected $B$ auxiliaries have opposite raw angle derivatives. Subtract an inactive angle variation with the opposite increment, giving the same trace-corrected doubled derivative as the active variation and cancelling its $U$ component. The opposite remainder is $(\nu/2)W\,\overline{\delta\Psi_B}$ because the reverse alias conjugates both codes. Here $\nu\overline{\Psi_B}=-4h$. Its phase sum relative to $h$ is $4d\theta_B$ on $W$. Subtracting the matched own term $2W\,\delta h$ gives $4d\theta_B-4d\theta_A=8d\theta_B\ne0$.

Among earlier pure directions with zero $B$ projection, the only ones on $W$ are multiples of the $B$ principal radial, since the two inactive shape directions are independent on $V_q$. The radial has zero phase sum. Thus the last direction raises the rank to 103.

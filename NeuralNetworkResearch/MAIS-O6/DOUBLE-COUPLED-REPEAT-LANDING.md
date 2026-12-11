# Repeated auxiliary harmonics opposite a principal landing

In a both-sided $(4,4,1)$ width-nine exact fit with two quotient-supported slots per orbit, suppose $A$ has repeated auxiliary harmonics and $B$ has an auxiliary duplicating a principal harmonic. Then $\lambda\ge103/2$.

Use the repeated forms $h+d_1,h+d_2$ and readouts $V_1,V_2$ of the [repeat-reflection calculation](DOUBLE-COUPLED-REPEAT-REFLECTION.md). Set $U=V_1+V_2$ and $W=d_1V_1+d_2V_2$. The $A$ doubles lie on $U$, and its fundamental is $2Wh$. In $B$ write $p+e$ for the first principal duplicate and $q$ for the remaining auxiliary. The $A$ doubled rank is one, so $q$ has zero offset and $V_p=\zeta U$. The $B$ doubles lie on $V_q=\xi W$. Set $\eta_B=\zeta e$. The pure square span is $1,h,p$.

Use principal ratios $r,\tau>0$, signed auxiliary ratios $t,s$, and auxiliary angles $\theta,\psi$ in $A,B$. Both auxiliary angles are off the principal axes. Put $\alpha=t/r$ and $\beta=s/\tau$. The trace-corrected doubled pairs of $h,q$ in physical codes satisfy $\Psi_A=-4\eta_B p$ and $\xi\overline{\Psi_B}=-4h$. The reverse alias conjugates both codes.

## First 101 ranks

The [off-diagonal calculation for a repeated orbit](DOUBLE-COUPLED-REPEAT-REFLECTION.md#first-93-ranks) gives 28, since $B$ has independent auxiliary side directions. The scalar orbit quotients contribute 14 and 13. Both principal pairs give nine with the constant and three opposite mixed ranks. The repeated squares add two independent restrictions in $A$. In $B$, $q^2$ adds a nonradial quadratic while the duplicate restricts to a constant. The constant channel gives 15, the supported squares 18 and the supported skews four. This gives 92.

Four repeated $A$ shape directions and the $A$ principal radial fill the $B$ fundamental quotient modulo $p$ on $U$ and its tangent plane $T_A$ on $W$. They inject into this quotient. The inactive $q$ ratio and angle give two pure $A$ directions on $W$, whose plane is $T_B$ modulo $h$. This gives 99.

Let $G=(1,-\tau^2)$ and $J=(\mathrm i,\mathrm i\tau^2)$ in the principal $B$ doubled coordinates. The $B$ principal radial gives pure $A$ with code $G$ after the reverse alias on $-V_p-\beta V_q$. The duplicate angle gives opposite code $J$ on $V_p$. Cancel its own $B$ term on $U$ by a common $A$ shape change and the $A$ radial. The compensating own $A$ contribution is on $W$. The classes of $G,J$ are independent modulo $\Psi_B$: the map $(L,R)\mapsto R+\tau^2\overline L$ kills both, but annihilating the doubled code of $q$ would require $(s/\tau)e^{2\mathrm i\psi}=1$. Their $U$ components therefore give two more independent directions.

## A further regular direction

Vary $p+e$ by the left harmonic of $p$ minus its right harmonic. Its own fundamental changes by $2\eta_B$ times this contrast on $U$, and its opposite doubled variation gives $G$ on $V_p$. Add the $B$ principal radial so the opposite component is $-\beta V_q\overline G$. Cancel the $B$ contrast by a common $A$ ratio change and the $A$ radial on $U$.

In the relative coordinates of the repeat-reflection proof, the target contrast divided by $-2\eta_B$ has $D=2$, $\Sigma=0$ and zero left phase. The shape change $dt/t=1$ gives $D=1$ with left phase $\alpha\sin(2\theta)/|L_A|^2$. The $A$ doubled radial scaled by $\alpha$ gives $D=1$ with the opposite left phase. Their sum matches the contrast. Here $L_A=e^{2\mathrm i\theta}-\alpha$ is the local left code.

The pure $A$ remainder on $W$ adds $-\beta\xi\overline G$ and subtracts $2\delta h$ from that common ratio change. Relative to $h$ the first term is $4\beta\overline{G/\Psi_B}$ by exactness, with $D=4$, $\Sigma=0$ and left phase $4\beta\sin(2\psi)/|L_B|^2$. The subtraction gives $D=-2$ and zero phase. At $D=2$, $\Sigma=0$, the tangent $T_B$ has left phase $-2\beta\sin(2\psi)/|L_B|^2$. The discrepancy is nonzero. Thus the remainder is independent of the two $W$-supported $A$ directions. The two preceding $U$ components are independent, and the first five pure directions inject into the $B$ quotient. This gives rank 102.

## The missing direction and its normal derivative

The $q$ offset gives $q$ in the $W$-supported $B$ quotient modulo $p$. The normal to $T_A$ is the left phase minus $(1-\alpha\cos(2\theta))\Sigma/|L_A|^2-\alpha\sin(2\theta)D/|L_A|^2$. The relative codes of $q$ are $e^{\mathrm i\psi}$ and $\beta e^{\mathrm i\psi}$. Multiplying the tested value by $|L_A|^2$ gives
$$
g=(\alpha^2-\beta+(\beta-1)\alpha\cos(2\theta))\sin\psi
-(\beta-1)\alpha\sin(2\theta)\cos\psi.
$$
If $g\ne0$, this adds the 103rd rank. If $\beta\ne1$, the cosine coefficient is nonzero, so $\partial_\psi g\ne0$ at a zero. If $\beta=1$ and $g=0$, then $\alpha=\pm1$ and $\partial_\alpha g=2\alpha\sin\psi\ne0$.

The exact magnitude equations are $\tau=r|t|$ and $|t|=\tau|s|$, giving $r^3=1/(|\alpha\beta|)$ and $\tau=r^2|\alpha|$. Thus $\alpha,\beta,\theta,\psi$ vary independently with fixed signs nearby. The phase equations on each side have linear parts $2\phi_A-\phi_B$ and $\phi_A+2\phi_B$ with determinant five. The mixed equations fix the effective triple readouts, and the pure matches fix the offset moments. Recover the repeated columns from their sum and moment with distinct offsets. In $B$ split the principal readout between the clean slot and the duplicate to realize its matched moment, keeping its nonzero offset fixed. Compensate the DC component with the constant column. These operations are analytic on a neighborhood of the base fit.

At rank 102 continue the counted representatives along this family. The moving $W$ test in the $B$ quotient kills them: the repeated shapes give only $T_A$ there and the remaining counted pure variations have zero $B$ projection there. Extend the test to the full residual after eliminating the mixed and projected responses. Subtract a fixed linear combination of the 102 continued representatives from the $q$ offset change to make it right-null at the base. The tested derivative along an exact tangent is a nonzero multiple of $dg$. The exact tangent has zero normal square, so the two-direction normal Hessian has rank two. The [quadratic-strip volume bound](SINGLE-FREQUENCY-RANK-COUNTEREXAMPLE.md#a-quadratic-normal-obstruction-at-the-rank-102-fit) yields $\lambda\ge103/2$.

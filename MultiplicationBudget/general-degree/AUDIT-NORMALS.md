# Independent audit of the two defect normals

This audit concerns [DEFECT-SECONDARY](DEFECT-SECONDARY.md). The variable $\alpha$ of the independent script equals half the parameter in that note. See the [replay](defect-normals-cross-replay.txt).

The independent verifier [defect_normals_cross.py](defect_normals_cross.py) uses no project imports.
It works with actual signed powers of the large shift, without
extracting any real fourth root on the negative tail.
If $P$ is the mark and $b$ the Catalan root it uses
$$
 S_*=\sqrt{P^2+4bZ},\quad Q=(P+S_*)/2,\quad
 C=Z/Q,\quad J=S_*/C,\quad F'=Q+[(J-b)\Delta]_++x^2 .
$$
Indeed $Q=P+bC$ and $J=(P+2bC)/C$.
With $\mathrm{drop}-4\deg_s$ as weight every input has
nonnegative weight. All tests use weight at most thirteen
including the cubic at $s^7$ and the seventh row at $s^6$.
One needs $J\Delta$ through drop 29 for $M_5$. As $\Delta$
starts at drop 12, $J$ is needed only through drop 17.
The square root and $C$ through drop 29 suffice.
The script reduces the ordinary twelfth and eighth rows in order.

Use $X=x_3$, $K=2UV_1$, $l=(V_1,U)$ in this note.
The two square jets $e_1,e_3$ have the notation of [RESIDUE-SIX](RESIDUE-SIX.md).
Put $A=A^\circ,\ B=B^\circ$ there and $D_z=(l\cdot z)'$.
The two projected square equations and two Laurent equations give
$$
  M-2D_z-c' K+e_1=0,\qquad -hc'-D_z+e_3=0,\qquad
  -2XD_z-X(c_*'K-M)+A=0,\qquad -2XD_z-Xhc_*'+B=0.
$$
Eliminating $M,c',c_*'$ gives
$D_z=B/X-e_3+h(e_1-A/X)/K$.
This verifies the signs of Dz in [defect_normals.py](defect_normals.py).

Write $Z_0=z_5$, $\Lambda=3X^2+2Z_0$, and denote the leading
$s^5$ terms of the three Laurent rows by $B_2,B_3,B_5$.
Before imposing the high equations the leading $s^8$ parts satisfy
$$
 \begin{aligned}
 V_1E_6^{[8]}+U E_5^{[8]}&=-\Lambda l\cdot z-X(V_1 B_2+U B_3),\\
 E_3^{[8]}-(v-e)E_6^{[8]}-(u-d)E_5^{[8]}
  &=-X(B_5+eB_2+dB_3)-2Z_0(h y_3-hg-l\cdot z).
 \end{aligned}
$$
These are identities for independent shape coordinates, also
checked directly. In the second jet, $Z_0=-X$ and the first
correction of $hy/s^3-hg-l\cdot z$ is $[s^2]C_{-1}$.
This gives exactly **plus** $2X\,C[21][13]$. The three Laurent
rows are bounded after the five prescriptions, giving the extra
positive terms $X(V_5+eV_2+dV_3)$ and $X A$.
The seventh-row combination $E_7-vE_{10}-uE_9$ needs no such
corrections because its leading term vanishes identically.
Here the $V_i$ inside the parentheses mean the static next
Laurent terms, distinct from the shape component $V_1$.

Thus after setting $Z_0=-X$, the next coefficients of
$l\cdot(E_6,E_5)$ and $l\cdot(E_{10},E_9)$ both include
$-\Lambda D_z$. The fixed-target normals differ from the
two displayed moving normals precisely by $9/14$ and $2/7$
times the two respective $l$-projections, by the head equations.
The independent script verifies the derivatives in the growing
divisor variables. In particular, using $f_1=p^{11}$,
$E_{*,-3}=-4p^{11}+O(p^8)$, $E_{*,-2}=O(p^{10})$ and
$i'=O(p^7)$ on [RESIDUE-FIVE](RESIDUE-FIVE.md), their two limits are
$$
 \frac{18}{7}\frac{Uh}{K} X(3X-2),\qquad
 \frac{8}{7}\frac U K X((3X-2)h-KX).
$$
No $b_L$, $t$, or quartic term affects them. The roots
$2/3,\ 2h/(3h-K)$ are simple near $h/(UV_1)=9/14$.
The required values for $d_\tau/(\alpha^2 UV_1/h)$ are
$3$ and $3-2UV_1/h$ respectively, exceeding $-4/5$
near that ratio. The minimum has limiting ratio $-4/5$
as $|\alpha|$ grows. Hence either sign of nonzero $\theta$
can be used, with a nonzero $j$ derivative.

For a pair of row forms let $P_i$ be their columns in row $i$,
$A=N_{54}, B=N_{53}$, and set
$M=[P_6+(B/14)P_3,\ P_5+(A/14)P_3]$.
A sufficient generic condition at each fixed $N$ is invertibility
of $M$ and both entries of $a=M^{-1}P_3$ nonzero.
First tune $X=2/3$ in any nonzero component of the leading
direction after applying $M^{-1}$, e.g. the first. The other
equation can be replaced by projecting against $l$ and
dividing by $s^7$, which is analytic since the order-eight
projection vanishes identically along the limiting family.
At the tuned point this second limit is
$(l\cdot a)\,32z_1z_2/3$. Fix $U$ large nonzero, solve
$V_1=-Ua_2/a_1$, and vary $V_1$ while keeping $X$ tuned.
The derivative is $32a_1 z_1z_2/3\ne0$. These choices keep
$h/(UV_1)$ as close to $9/14$ as needed, regardless of the
sign of $UV_1$. This proves the pair claim with the quantifier
**for every target, then for a generic pair**. The above
determinant test depends on $N$. It does not in itself prove
the reversed quantifier.

A single form follows by first taking a nonzero coefficient in
the basis $E_6,E_5,N_3,E_{10},E_9,N_7,E_{11}$.
An ordinary low pair uses the $s^8$ term and a choice of
$z$ avoiding the corresponding line. The $N_3$ term uses
the first limit above, since even the ordinary high pair has
only bounded $s^7$ coefficient as the divisor scale grows.
Then the ordinary high pair uses the $s^7$ term and $N_7$
uses the second limit, with $E_{11}=O(s^5)$ after the five
prescriptions. A pure eleventh form uses RESIDUE-SIX and
its different divisor window. All arguments preserve each sign
and separation as stated, with $s$ taken sufficiently large
after a finite divisor choice.

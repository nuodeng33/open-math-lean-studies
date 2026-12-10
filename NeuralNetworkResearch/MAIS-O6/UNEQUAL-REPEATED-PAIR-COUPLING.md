# Unequal-amplitude extension for repeated-pair couplings

Use the both-sided order-five, width-nine setting from the [balanced repeated-pair calculation](BALANCED-REPEATED-PAIR-COUPLING.md), with two principal neurons and a repeated pair in each orbit. Here the two principal pairs may have arbitrary positive right-to-left amplitude ratios. Every exact fit in this larger subclass still satisfies
$$
\lambda\ge51.5.
$$
This proof does not cover the doubly coupled cases without the stated repeated pairs.

## 1. Ratios and pure projection formulas

Use the parameters and output-plane basis of the balanced calculation. After normalizing the principal left amplitudes and choosing their right frames, their preactivations in orbit $k$ now have linear parts
$$
A_1+\sigma_k B_1,\qquad A_2-\sigma_k B_2,
\qquad \sigma_k>0.
$$
In the repeated pair keep the left amplitude one and write the signed right amplitude as $r_k=\sigma_k\rho_k$. The relative angle $\delta_k$ and $C_k,S_k,z_k$ have the same meaning as before. In particular $S_k\ne0$. The two left and right doubled nuisance coefficients from the own-line output are
$$
\frac{w_k}{2}(1-\rho_k\bar z_k),\qquad
\frac{w_k\sigma_k^2}{2}(\rho_k^2-\rho_k\bar z_k).
$$
Their norm ratio is $\sigma_k^2 |\rho_k|$. The opposite orbit's repeated pure term must cancel this same vector, so $|r_\ell|=\sigma_k|r_k|$. Consequently $\sigma_1\sigma_2=1$. If the principal pair amplitudes are unequal, it also follows that the two $|\rho_k|$ cannot both be one. As before, define $a_k=g_k/w_k$. All of
$$
a_k=-2w_\ell\eta_\ell/w_k,\qquad
a_1a_2=4\eta_1\eta_2,\qquad
\Delta_k=1+\rho_k^2-2\rho_k C_k=4a_k^2
$$
hold, using the left nuisance coefficient for the last identity.

The rank counts outside the final pure directions are unchanged. They give $15$ ranks in the constant output channel, $44$ projected ranks in the two principal scalar channels, $28$ mixed ranks in the two-dimensional coupled output space $V$, and six pure constant and mean ranks there. The proofs use only nonzero amplitudes and independence of the principal structures. In particular, the square of a repeated shape still has a nonradial quadratic restriction to the common zero plane of the principal linear forms. Its linear restriction there is nonzero since $S_k\ne0$.

The auxiliary difference variations $A_k$, normalized principal-square variations $B_k$, and principal rotations $T_k$ from the [pure calculation](BALANCED-REPEATED-PAIR-COUPLING.md#3-further-pure-directions) have exactly the same projected formulas. For example, a compensating right perpendicular coefficient in the unit right frame is now $\sigma_k$ times its value in the balanced case; when expressed relative to the actual signed harmonic $v_k$, the same factor cancels. In the right doubled coefficients the factor $\sigma_k^2$ cancels against the right doubled nuisance. Therefore the $A_k$ still give four independent difference directions, and the rotations $T_k$ still give the single independent imbalance line spanned by $(2\eta_1 e_2,a_1 e_1)$. Both rotations have zero transverse sums.

## 2. A refined principal-square calculation

After quotienting by the $A_k$ differences, write $P_k$ for the transverse sum in orbit $k$ and $I_k$ for its corrected imbalance. Set
$$
\chi_k=\frac{1-\rho_k^2}{2\rho_k S_k},\qquad
p_k=\frac{\epsilon_k a_k}{2},\qquad
K_k=\frac{a_k}{2}(\chi_k-\epsilon_k\chi_\ell).
$$
Normalize each $B_k$ by its factor $2S_k/\rho_k$. Before the additional change of coordinates $I_k\mapsto I_k-\chi_k P_k$, the normalized $B_k(v)$ has own and opposite imbalance components $\chi_k M_kv$ and $a_k\chi_k v/2$. Here is an algebraic check. In the notation of the balanced proof, put
$$
b_L=\frac{C^2+iS(1/\rho-C)}{1-\rho\bar z},
\qquad
b_R=\frac{C^2-2\rho C+iS(\rho-C)}{\rho^2-\rho\bar z}.
$$
Remove the opposite difference of $B_k$ by subtracting $\gamma A_k$, where
$$
\gamma=-\frac{\Delta\operatorname{Im}(b_L-b_R)}{2\rho S}
       =\frac{2C\rho+\rho^2-1}{2\rho^2}.
$$
Then $(2C/\rho-2\gamma)/(2S/\rho)=\chi_k$ and $(\operatorname{Re}(b_L-b_R)-\gamma)/(2S/\rho)=\chi_k/2$, giving the two imbalances above. The factor $\epsilon_k$ only changes the imaginary parts during aliasing and cancels in the formula for $\gamma$.

After subtracting $\chi_kP_k$ from each imbalance, the normalized columns have the following form, in the order $(P_1,P_2,I_1,I_2)$:
$$
B_1(v)=(M_1v,p_1v,0,K_1v),\qquad
B_2(v)=(p_2v,M_2v,K_2v,0).
$$
The transverse-sum map $\mathcal B$ has rank four unless $\zeta_1\zeta_2=-\eta_1\eta_2$, when it has rank three. The spin line, whose transverse sums vanish, is unchanged by the additional imbalance-coordinate change.

## 3. The off-mixed variation when the ratios differ

Use the same off-mixed variation
$$
O(v)=(v_1v_2-u_1u_2)v+v_2 M_1v-u_1 M_2v
$$
as in the balanced calculation. Here $v_k$ denotes a right harmonic, whereas $v\in V$ is the output coefficient in this formula. Its transverse sums are now $c_k v$, with
$$
c_k=\frac{(\sigma_k^2-1)\rho_k S_k}{4a_k}.
$$
Indeed its two product coefficients relative to the actual left and right harmonics in orbit $k$ are
$$
\frac{1-\rho_k\bar z_k}{4a_k},\qquad
\frac{\sigma_k^2\rho_k^2(1-\bar z_k/\rho_k)}{4a_k}.
$$
The products enter with opposite signs, which gives the sum formula. When $\sigma_1\ne1$, both $c_1$ and $c_2$ are nonzero since $\sigma_1\sigma_2=1$.

After removing the $A_k$ differences and making the imbalance-coordinate change of Section 2, the remaining imbalances of $O(v)$ have the form
$$
I_1=(q_1 I-M_2+s_1 M_1)v,\qquad
I_2=(q_2 I-M_1+s_2 M_2)v.
$$
The scalars $q_k,s_k$ depend only on the repeated shapes, the principal amplitudes and the nuisance coefficients $a_k$. Their exact values are not needed. To check this dependence, the two raw product imbalances and differences are scalar maps on $V$. The auxiliary bias terms $v_2 M_1v-u_1 M_2v$ have zero transverse components and contribute $-M_2v,-M_1v$ to the two raw imbalances. Removing differences subtracts suitable $A_k$ columns, each of which adds only a scalar map to the opposite imbalance and a scalar multiple of $M_k$ to its own imbalance. Subtracting $\chi_k P_k$ also changes only the scalar maps. In particular $q_k,s_k$ stay fixed when the two repeated means and same-line output share vary with the split deformation of the balanced proof.

## 4. The singular transverse-sum case

Suppose $\mathcal B$ has rank three and $\sigma_1\ne1$. In the output basis $(e_1,e_2)$ its sum kernel has coefficients $(\beta_1,\beta_2)$ with $\beta_{1,2}\ne0$ and $\beta_{2,1}\ne0$. Indeed $\beta_1$ lies in the kernel of $M_2M_1+\eta_1\eta_2I$, an upper triangular matrix with nonzero first diagonal entry. Then $\beta_2=-M_1\beta_1/p_2$, and its first component is nonzero because $\zeta_1\ne0$. The sum-kernel column of $B$ has imbalances $K_2\beta_2,K_1\beta_1$. Since $\epsilon_1=1$ and $\epsilon_2=-1$, both $K_k$ can vanish only when both $\chi_k=0$. This is excluded by the amplitude relation in Section 1. Thus the kernel column has nonzero imbalance either along $e_1$ in orbit $1$ or along $e_2$ in orbit $2$. These are outside the spin line. Consequently the four $B$ directions remain independent, including one additional imbalance, even at singularity of their sum projection.

The $O$ variation supplies the missing transverse sum. In the singular case, solving
$$
M_1\beta_1+p_2\beta_2=P_1,qquad
p_1\beta_1+M_2\beta_2=P_2
$$
requires the second coordinate of $P_2-M_2 P_1/p_2$ to vanish, as follows from the zero bottom row of $M_2M_1+\eta_1\eta_2I$. For $(P_1,P_2)=(c_1v,c_2v)$ its second coordinate is $c_2 v_2-c_1\zeta_2 v_1/p_2$, nonzero as a function of $v$. The ranks therefore total at least
$$
15+44+28+6+4+4+1+1=103 .
$$

## 5. The nonsingular transverse-sum case

If $\mathcal B$ is nonsingular, the directions before $O$ already give rank $102$. If the full rank is $103$ or higher, nothing more is needed. Otherwise remove the sums of $O(v)$ by subtracting $B_1(\beta_1)+B_2(\beta_2)$, for the unique solution $\mathcal B(\beta_1,\beta_2)=(c_1v,c_2v)$. The two components needed for the corrected imbalance projections are given by
$$
\begin{pmatrix}\zeta_1&p_2\\p_1&\zeta_2\end{pmatrix}
\begin{pmatrix}\beta_{1,2}\\\beta_{2,1}\end{pmatrix}
=\begin{pmatrix}c_1v_1\\c_2v_2\end{pmatrix}.
$$
Put $D=\zeta_1\zeta_2-p_1p_2\ne0$. The spin line vanishes on the tests reading the $e_1$ component of $I_1$ and the $e_2$ component of $I_2$. Their coefficients on $v_1$ and $v_2$, respectively, after removing the $B$ contribution, are
$$
q_1-\tau_2+\frac{K_2p_1c_1}{D},\qquad
q_2-\tau_1+\frac{K_1p_2c_2}{D}.
$$
At rank exactly $102$ both coefficients must vanish. The following split deformation changes at least one of them to first order.

Keep the two harmonics, their product and bias difference, and all nuisance coefficients fixed. Vary the same-line output split $w_{k,1}=\theta w_k$ with $d_{k,1}=(1-\theta)D_k$, $d_{k,2}=-\theta D_k$, where $D_k=d_{k,1}-d_{k,2}\ne0$ is fixed. This is the [exact auxiliary split family](BALANCED-REPEATED-PAIR-COUPLING.md#4-the-off-diagonal-mixed-null-direction-and-the-learning-coefficient), and gives $\tau_k'=-2D_k\ne0$. If $K_2=0$, vary the split in orbit $2$; the first coefficient then has derivative $-\tau_2'\ne0$. If $K_2\ne0$, vary the split in orbit $1$. Since $p_1c_1\ne0$, either the first coefficient has nonzero derivative, or $\zeta_2\zeta_1'=0$. In the latter case $D'=0$, and the second coefficient has derivative $-\tau_1'\ne0$.

As in the balanced case, extend the chosen imbalance test to a smooth left-null test for the (102) independent counted directions. Remove the values on the $B$ sums using their nonsingular matrix, and remove the earlier mixed and quotient directions by linear algebra. At the point of rank $102$, the selected $O$ variation can be corrected by subtracting a combination of these directions to make a right-null vector. Using the same correction along the split family leaves the tested derivative unchanged. Thus the nonzero coefficient derivative certifies a mixed normal Hessian entry between an exact-family tangent and a right-null direction. The first direction has zero normal square, giving a rank-two normal Hessian restriction. The [quadratic-strip estimate](SINGLE-FREQUENCY-RANK-COUNTEREXAMPLE.md#a-quadratic-normal-obstruction-at-the-rank-102-fit) yields $\lambda\ge51.5$.

This covers unequal principal amplitudes and, together with the balanced calculation, both amplitude cases in the repeated-pair subclass.

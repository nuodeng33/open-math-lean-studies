# Learning coefficient on the uncoupled four-four-one stratum

For $p=5$ and width nine, consider the [uncoupled stratum](UNCOUPLED-FOURIER-RANK.md) in which each nonzero real frequency orbit has four neurons, the output columns of those four neurons span their corresponding target output plane, and the remaining neuron has constant preactivation. At every exact fit of this stratum,
$$
\lambda\ge\frac{103}{2}.
$$
The result includes the ranks $101$ and $102$ on this stratum, which occur when a mixed-null contribution lies in an opposite mean plane. It imposes no assumption on the norm of the parameters. The local coefficient is taken in the full real parameter space.

## 1. A ratio for the mixed-null term

Use the two paired groups in each orbit from the [rank computation](UNCOUPLED-FOURIER-RANK.md#paired-structure). Within a pair $j$ in orbit $k$, identify the two real Fourier coefficients with a complex number. After the per-unit rescalings making the two output columns identical, write the left vectors as $a_j e^{i\theta_j}, ia_j e^{i\theta_j}$ and the corresponding right vectors as $b_j e^{i\phi_j},-ib_j e^{i\phi_j}$. Here $a_j,b_j>0$ and $\rho_j=b_j/a_j$. Set $z_j=e^{i(\theta_j+\phi_j)}$ and $\omega_j=e^{i(\theta_j-\phi_j)}$.

The pair sum has mixed complex direction $z_j$ in the target plane. Its pair difference has mixed complex direction $\omega_j$ in the complementary two-dimensional plane. Both descriptions follow by writing the mixed products as the two coordinates $x y$ and $x\overline y$. In particular, the two $z_j$ are nonproportional over $\mathbb R$. If the mixed span of this orbit has dimension three, the two $\omega_j$ are equal up to sign. Switch the order of the two units in one pair if necessary to use one value $\omega$. The mixed-null combination is then the difference of the two within-pair differences, each divided by $a_j b_j$. Its left and right pure double-frequency terms have complex coefficients proportional, with the same positive normalization, to
$$
L=\omega\left(\frac{z_1}{\rho_1}-\frac{z_2}{\rho_2}\right),
\qquad
R=\overline\omega\left(\rho_1 z_1-\rho_2 z_2\right).
$$
Neither is zero. Because $|z_1|=|z_2|=1$,
$$
\frac{\|R\|}{\|L\|}=\rho_1\rho_2.
$$
The two coefficients are read in the other input orbit after doubling, with possible simultaneous conjugation. This preserves their norms and the displayed ratio.

## 2. The normal derivative of each landing

The exact rank from the [rank formula](UNCOUPLED-FOURIER-RANK.md#summing-the-five-channels) is $97+r_1+r_2-C$. Here $r_k\in\{3,4\}$ is the mixed span dimension and $C$ counts the times a mixed-null pure term lies in the mean plane of a pair of the other orbit. Only when $r_1=r_2=3$ and $C>0$ is the rank less than $103$. In that case the rank is $103-C$, and each orbit supplies at most one such landing.

There is a real-analytic family of exact fits through the given fit with four independently variable log ratios $\log\rho_{k,j}$. Vary the positive amplitudes within each pair by changing its ratio while keeping the product $a_j b_j$ fixed. This keeps all mixed products unchanged. The pair's pure doubled terms continue canceling within the pair. The change in its constant contribution is absorbed by the output column of the constant unit, keeping the preactivation of that unit fixed. The nonconstant output columns do not change. This family is also holomorphic in the complexified parameters near the starting point.

For a landing from orbit $\ell$ into pair $j$ of orbit $k$, consider the output channel of that pair. The mean derivative, obtained by varying the two preactivation constants of the pair, is the graph of $\rho_{k,j}F_{k,j}$, where $F_{k,j}$ is its real orthogonal reflection in the left and right harmonic coordinates. Along the exact family construct a vector $e$ of parameter variations as follows. Its output variations in orbit $\ell$ send the mixed-null combination into this channel of orbit $k$. Its two mean variations in the receiving pair cancel the left pure coefficient $L$. This can be done uniquely, since the pair's left vectors are a basis. The mixed-null vector can be taken constant along the family, because all its mixed products stay fixed. The remaining derivative lies in just this channel, is pure of frequency $k$, and has coefficients
$$
J e=\left(0,R-\rho_{k,j} F_{k,j} L\right).
$$
In particular $e$ is in the kernel at the starting point.

At a landing the Jacobian's image in the pure left-plus-right frequency-$k$ space of this scalar output channel is exactly the receiving mean plane. This follows from the scalar rank calculation. A derivative with zero projection to the off-diagonal mixed blocks cannot use the eight other-orbit input directions. Its remaining contribution from the other orbit must be mixed-null to have zero other-orbit mixed component. At a landing this contribution is already in the mean plane. The other within-orbit derivatives are either constant, doubled, or mixed, and cannot contribute any new pure fundamental direction.

It follows that the pure-sector functional
$$
(L',R')\longmapsto
\frac{\langle R,R'\rangle}{\|R\|^2}
-\frac{\langle L,L'\rangle}{\|L\|^2},
$$
evaluated with $L,R$ at the landing, extends to a linear functional $\eta$ in the left kernel of the full Jacobian, supported on this scalar output channel. In fact the displayed functional vanishes on the graph because $R=\rho_{k,j}F_{k,j}L$, and the image intersects this sector only in that graph. Extend it first to the sum of the image and the pure sector by setting it to zero on the image, then to all functions in the scalar channel by linear algebra.

Let $t$ be the tangent of any parameter path in the exact family. Differentiate the mismatch in $Je$ along the path and evaluate $\eta$. The derivative of the variable vector $e$ makes no contribution under $\eta J=0$. Since $F_{k,j}$ is orthogonal, the right coefficient in the graph has norm $\rho_{k,j}\|L\|$. The normal Hessian therefore satisfies
$$
\eta D^2F(t,e)
=d\bigl(\log\rho_{\ell,1}+\log\rho_{\ell,2}-\log\rho_{k,j}\bigr)(t),
$$
where $F$ is the residual map in this formula. In detail, projecting the derivative of $R-\rho_{k,j}F_{k,j}L$ onto the base $R$ and dividing by $\|R\|^2$ subtracts the two log-norm derivatives. At the base point both vectors being differentiated have the same value $R$.

For a single landing take a unit log-ratio tangent in its source orbit. The displayed derivative is one. For two landings, relabel both receiving pairs to have index $1$. The two ratio differences are
$$
\begin{aligned}
\log\rho_{2,1}+\log\rho_{2,2}-\log\rho_{1,1},\\
\log\rho_{1,1}+\log\rho_{1,2}-\log\rho_{2,1}.
\end{aligned}
$$
Use as tangents the unit changes of $\log\rho_{2,2}$ and $\log\rho_{1,2}$, respectively. These derivatives form the identity matrix. The two extra kernel vectors $e_i$ have Jacobian residuals in distinct output channels along the whole family, so the test $\eta_i$ gives zero for the other vector. The selected tangent vectors and extra kernel vectors are independent. The tangents vary nonconstant input amplitudes and only the DC output column; each extra kernel vector instead varies nonconstant output columns in its source orbit, and the two source orbits differ.

## 3. Learning-coefficient bound

Choose local coordinates $(z,x,y,u)$ near the fit. The $z$ directions span a complement of the Jacobian kernel, the $x$ directions are the $C$ extra kernel vectors, the $y$ coordinates parameterize the selected $C$ exact-family tangents, and $u$ completes the kernel. More precisely, the coordinate map is the exact family as a function of $y$, plus the fixed directions of $z,x,u$ in parameter space. Its derivative is invertible by the independence just proved. In these coordinates the residual is identically zero when $z=x=u=0$. In particular there are no pure-$y$ terms.

Complexify the map and give the variables $(z,x,y,u)$ weights $(5,3,2,5)$. For nonzero complex $s$, rescale these variables by the corresponding powers of $s$ and divide the residual by $s^5$. The resulting residual tends holomorphically to
$$
Jz+\sum_{i,j} D^2F(t_i,e_j)y_i x_j .
$$
The weighted limit has no term of lower weight, because the linear terms along the kernel vanish and there are no pure-$y$ terms. Changes of source coordinates contribute only Jacobian-image terms to the mixed Hessian and therefore do not change the two normal tests.

The limit ideal contains $\operatorname{rank}J$ independent linear-in-$z$ coordinates, each with at most a quadratic shift in $(x,y)$, and contains the $C$ disjoint products $x_i y_i$ by the normal derivatives. A triangular coordinate change removes the shifts in $z$. The complex singularity exponent of this subideal is at least $\operatorname{rank}J+C=103$. This lower bound follows by integrating negative powers of the squared norm of the linear coordinates and of each squared product separately, with each factor's exponent approaching its threshold. The weighted arithmetic-geometric mean inequality then gives integrability of the matching negative power of the sum.

By [Demailly–Kollár semicontinuity](https://www.numdam.org/item/?id=ASENS_2001_4_34_4_525_0), the complex singularity exponent of the original residual is at least that of the limit. The log norms converge locally in $L^1$: they are bounded above locally, converge pointwise off the null zero set of the limit, and are bounded below by the log modulus of a component converging to a nonzero holomorphic function, whose log modulus converges locally in $L^1$. For nonzero $s$ the scaling is invertible, so each member has the original exponent. The real learning coefficient is at least half this complex exponent by [real principalization and complexification](SINGLE-FREQUENCY-RANK-COUNTEREXAMPLE.md#a-four-dimensional-kernel-calculation-at-the-rank-101-fit).

If the Jacobian has rank at least $103$, the ordinary rank lower bound already gives $\lambda\ge103/2$. Together the two cases prove the stratum-wide claim.

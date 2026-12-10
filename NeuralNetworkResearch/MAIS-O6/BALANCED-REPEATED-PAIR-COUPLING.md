# A learning-coefficient bound for balanced repeated-pair couplings

For order five and width nine, consider a both-sided coupled single-frequency exact fit with four neurons per nonzero frequency orbit and one constant neuron. Write $E_1,E_2$ for the two target output planes and suppose the orbit output spans are $E_1\oplus L_2$ and $E_2\oplus L_1$, where $L_k\subset E_k$ is a line. In each orbit, impose the following two conditions.

- Exactly two output columns survive projection to $E_k/L_k$. Call these neurons the principal pair. The other two have identical linear preactivations after allowed per-neuron rescalings, with independently variable constants.
- The principal pair has equal left and right Fourier amplitude after putting it in the orthogonal pair form below.

Then every exact fit in this subclass has $\lambda\ge51.5$. The [rank-three example](DOUBLE-COUPLED-RANK-THREE-EXAMPLE.md) belongs to this subclass. The result leaves unequal principal amplitudes and other both-sided couplings open.

## 1. Shape and coupling equations

Fix nonzero basis vectors $e_k\in L_k$ and let $V=L_1\oplus L_2$. Indices $k$ and $\ell$ below are the two distinct orbits. The mixed-product span has dimension precisely three in each orbit, because it has dimension at least three, and the orbit has four units and a three-dimensional output span. In the scalar quotient $E_k/L_k$ both pure harmonics vanish. Thus the two principal neurons have orthogonal left vectors, orthogonal right vectors, and zero preactivation constants. Indeed the scalar mixed target has rank two, and vanishing doubled terms make the two weighted outer-product sums scalar, which forces orthogonality and matching weighted norms. Vanishing fundamentals and independence of the two left vectors force their two constants to vanish. Rescale both neurons so their left amplitudes are one. By the balanced hypothesis their right amplitudes are then one as well.

With appropriate orthonormal coordinates $A_1,A_2$ on the left frequency and $B_1,B_2$ on the right frequency, the principal preactivations are
$$
A_1+B_1,\qquad A_2-B_2 .
$$
The mixed span has a one-dimensional annihilator, proportional in these coordinates to the skew matrix, since it contains the target trace-free plane and a diagonal mixed product from a principal neuron. Thus the two repeated linear preactivations have left and right coefficients on the same line, with a signed relative amplitude $\rho_k\ne0$. Normalize their common left amplitude to one and write their preactivations
$$
u_k+v_k+d_{k,i},\qquad
u_k=\cos\delta_k\, A_1+\sin\delta_k\, A_2,\qquad
v_k=\rho_k(\cos\delta_k\, B_1+\sin\delta_k\, B_2),
\qquad i=1,2.
$$
Put $C_k=\cos(2\delta_k)$ and $S_k=\sin(2\delta_k)$. The mixed span has rank three, so $S_k\ne0$.

Their two output columns are
$$
w_{k,1}e_k+N_k e_\ell,\qquad w_{k,2}e_k-N_k e_\ell.
$$
In fact the mixed-null coefficients lie on the repeated shape, hence the principal columns have no $e_\ell$ components. The nonzero third output direction forces $N_k\ne0$. Set $w_k=w_{k,1}+w_{k,2}$. Then $w_k\ne0$ because the repeated mixed matrix is necessary to realize the whole target plane. Consequently the two repeated columns form a basis of $V$.

The doubled term on $e_k$ before aliasing, in the left harmonic basis aligned to $u_k$ and the right basis aligned to the unit harmonic $v_k/\rho_k$, is the pair of complex coefficients
$$
\frac{w_k}{2}(1-\rho_k \bar z_k),\qquad
\frac{w_k}{2}(\rho_k^2-\rho_k\bar z_k),
\qquad z_k=C_k+iS_k.
$$
For example, the sum of the two scalar principal coefficients weighted by their mixed traces gives $p_1-p_2=-w_k\rho_k$. The two squared principal directions have opposite doubled harmonics, so their contribution on either side is $-w_k\rho_k/2$ in the principal frame. Adding the repeated squares and rotating to the repeated frame gives the formulas. Both coefficients are nonzero. Their norm ratio is $|\rho_k|$.

The doubled term on $e_\ell$ is zero, because it is the difference of the two repeated squares. Hence exactness forces $w_{k,1}d_{k,1}+w_{k,2}d_{k,2}=0$. The other orbit's nonzero doubled term is canceled by the $e_\ell$ fundamental term from orbit $k$. As a result, $d_{k,1}\ne d_{k,2}$. Define the bias operator $M_k$ on $V$ by multiplying each of the two repeated output columns by its own constant. Write
$$
M_ke_k=\eta_k e_\ell,\qquad
M_ke_\ell=\zeta_k e_k+\tau_k e_\ell.
$$
Here $\eta_k=N_k(d_{k,1}-d_{k,2})/w_k\ne0$ and $\tau_k=d_{k,1}+d_{k,2}$. The doubled nuisance on $e_k$, after aliasing to orbit $\ell$, is $g_k(u_\ell+v_\ell)$, where $g_k=-2w_\ell\eta_\ell$. Matching left norms and using the ratio of the two doubled coefficients gives
$$
a_k=g_k/w_k,\qquad
a_1a_2=4\eta_1\eta_2,\qquad
\Delta_k=1+\rho_k^2-2\rho_k C_k=4a_k^2,
\qquad |\rho_1|=|\rho_2|.
$$

## 2. A rank count outside the last pure directions

Use five scalar output coordinates, consisting of the line of the constant neuron's column, the two quotient directions of $E_k/L_k$, and the two lines of $V$. The constant neuron's column is independent of $E_1+E_2$, since its constant output projection is the nonzero target constant. Its scalar channel has at least $15$ ranks, from nine additive directions and the two three-dimensional mixed spans.

In the scalar quotient direction of one orbit, the principal pair supplies $17$ ranks as in the [uncoupled calculation](UNCOUPLED-FOURIER-RANK.md#one-nonconstant-scalar-output-channel). Its two own repeated-neuron squares add two ranks. To see this, one square has a nonradial homogeneous quadratic restriction to the common zero plane of the principal preactivations. The repeated linear form is nonzero on that plane since its left direction is neither principal direction and its right side is parallel to its left in the rotated coordinates. The difference of the repeated squares has no quadratic part and its fundamental part is the repeated linear form times a nonzero constant. It is outside the principal mean plane by the same nonvanishing restriction. The other orbit supplies three more ranks by its mixed projection. Thus the two projected scalar channels have at least $44$ ranks in total. Their possible components in $V$ can be ignored in a lower bound once independent directions are constructed with output supported in $V$.

The repeated units' input derivatives can be taken to have any coefficient in $V$, because their two output columns form a basis there. On each off-diagonal mixed block this gives the sum of the tensor spaces with a fixed left or a fixed right repeated vector. The sum has dimension three per scalar output, so the two off-diagonal blocks contribute $12$ ranks in $V$. For each diagonal mixed block the analogous repeated-unit directions give three dimensions per scalar output. One principal square adds the missing mixed direction: projecting onto the product of the two directions perpendicular to the repeated vectors gives a nonzero coefficient. The diagonal blocks therefore contribute $16$ further ranks in $V$.

For pure directions in $V$ with no mixed part, use the constant neuron's output derivatives and independent changes in the repeated units' offsets. They give six ranks, namely the constants and the two means $u_k+v_k$, each with any coefficient in $V$. All further pure directions are counted modulo these six. In that quotient, a pure term on orbit $k$ is described by three vectors in $V$: its real imbalance $I_k$ (the difference of its coefficients along $u_k,v_k$), the sum $P_k$ of its perpendicular left and right coefficients, and their difference $Q_k$. Perpendicular directions are taken by increasing the coefficient angle in the corresponding real Fourier plane, relative to the actual signed auxiliary harmonics.

## 3. Further pure directions

The alias from orbit $1$ to $2$ preserves complex angles and that from orbit $2$ to $1$ conjugates. Write $\epsilon_1=1$, $\epsilon_2=-1$. If an auxiliary input variation on an orbit has additive direction $h$ and effective output coefficient $v\in V$, the variation is $(u_k+v_k)h\,v+h\,M_kv$ after absorbing the overall factor two. The following three types of variations all have zero mixed component in the full result.

1. Use a repeated-unit input change with $h=u_k-v_k$. Write this variation as $A_k(v)$. It gives $I_k=2M_kv$, and at the opposite orbit it gives
   $$
   I_\ell=a_k v,\qquad Q_\ell=b_k v,\qquad
   b_k=-2\epsilon_k a_k\rho_k S_k/\Delta_k\ne0.
   $$
   Both transverse sums are zero. For the transfer calculation the two ratios to the doubled nuisance are $1/(1-\rho_k\bar z_k)$ and $-1/(1-\bar z_k/\rho_k)$. The latter is the conjugate of the former minus one. This proves all the displayed coefficients including the alias sign.

2. Change the two principal output coefficients in proportions $\cos^2\delta_k,\sin^2\delta_k$ into any $v\in V$, and use repeated-unit input changes to cancel its mixed component. This gives a variation $B_k(v)$ with transverse sums
   $$
   P_k=\frac{2S_k}{\rho_k}M_kv,qquad
   P_\ell=\frac{\epsilon_k a_k S_k}{\rho_k}v.
   $$
   To see the cancellation, use orthonormal axes aligned with the repeated left vector and the repeated right unit vector $v_k/\rho_k$. Take the compensating left input perpendicular coefficient $S_k/\rho_k$, the right unit perpendicular coefficient $S_k$, and the right unit parallel coefficient $-2C_k$. The perpendicular coefficients relative to the actual signed harmonics are now both $S_k/\rho_k$, giving the own-orbit sum. The opposite doubled complex numerators, after removing their common factor $1/2$, are
   $$
   C_k^2+iS_k(1/\rho_k-C_k),\qquad
   C_k^2-2\rho_k C_k+iS_k(\rho_k-C_k).
   $$
   Divide by the corresponding nuisance numerators from Section 1. Their imaginary parts sum to $S_k/\rho_k$, giving the opposite sum after aliasing.

3. Rotate the principal preactivations of an orbit infinitesimally into one another. Their projected output columns are identical, so the derivative lies in $\mathbb R e_k$. Their own $e_k$ coefficients differ, since $p_1-p_2=-w_k\rho_k\ne0$. Up to a nonzero prefactor, the derivative is their product times $e_k$. Its mixed part is skew in the two principal bases and can be canceled by repeated-unit changes with perpendicular coefficients $-1/\rho_k$ on the left and $1$ on the right unit harmonic. Denote this combined variation by $T_k$. Then
   $$
   Q_k=-2 M_k e_k/\rho_k,\qquad Q_\ell=-2\epsilon_k a_k e_k/\rho_k,
   $$
   and both imbalances and sums are zero. For the opposite terms, the doubled numerators in the repeated bases after the common factor $1/2$ is removed are $S_k+i(C_k-1/\rho_k)$ and $-S_k+i(\rho_k-C_k)$. After dividing by the nuisance numerators their real parts vanish and their imaginary parts are $-1/\rho_k,1/\rho_k$.

The two $A_k$ maps give four independent difference directions. Quotient by them using corrected imbalances
$$
\widehat I_k
 =I_k-\frac{a_\ell}{b_\ell}Q_k-\frac{2M_k}{b_k}Q_\ell .
$$
The two $B_k$ maps on the sums, after dividing their columns by $2S_k/\rho_k$, give the block matrix
$$
\mathcal B=\begin{pmatrix} M_1&\epsilon_2 a_2 I/2\\
                             \epsilon_1 a_1 I/2&M_2\end{pmatrix}.
$$
Since $a_1a_2=4\eta_1\eta_2$ and $\epsilon_1\epsilon_2=-1$, its nullity is the nullity of $M_2M_1+\eta_1\eta_2 I$. The eigenvalues of $M_2M_1$ are $\eta_1\eta_2$ and $\zeta_1\zeta_2$, since in the ordered output basis $(e_1,e_2)$ one has $M_1e_1=\eta_1e_2$ and $M_2e_2=\eta_2e_1$. Thus $\mathcal B$ has rank four except on $\zeta_1\zeta_2=-\eta_1\eta_2$, where it has rank three.

Modulo the $A_k$ maps the spin variations have corrected imbalances along the same line. For $T_1$ their two coordinates are proportional to
$$
(2\eta_1 e_2,\ a_1 e_1),
$$
and for $T_2$ they are proportional to $(a_2 e_2,\ 2\eta_2 e_1)$, the same line because $a_1a_2=4\eta_1\eta_2$. At least one proportionality factor is nonzero. More explicitly, set $p_k=\Delta_k/(\rho_k^2 S_k)$. The respective factors, up to an overall minus sign, are
$$
p_k+\frac{\epsilon_\ell\rho_\ell}{2\rho_k}p_\ell .
$$
They cannot both vanish because the product of the two off-diagonal multipliers is $-1/4$. This gives a single independent imbalance direction beyond the difference and sum counts.

## 4. The off-diagonal mixed-null direction and the learning coefficient

An additional variation $O(v)$ supported in $V$ is obtained by choosing the repeated-unit input variations $h=v_2$ in the first orbit and $h=-u_1$ in the second. Their off-diagonal mixed contributions cancel. The pure result is
$$
(v_1v_2-u_1u_2)v+v_2 M_1v-u_1 M_2v .
$$
The product coefficients relative to the actual left and right harmonics in orbit $k$ are
$$
\frac{1-\rho_k\bar z_k}{4a_k},\qquad
\frac{\rho_k^2(1-\bar z_k/\rho_k)}{4a_k}.
$$
For example, the left product on orbit $1$ has relative coefficient $u_2\overline{u_1}/(2u_1)$ in complex harmonic coordinates, and the nuisance relation $g_1u_2=(w_1/2)u_1^2(1-\rho_1\bar z_1)$ gives the first formula. For orbit $2$ use the conjugate nuisance relation and the frequency-sum alias. The right calculation differs only by the squared amplitude of the signed harmonic. Since both principal pairs are balanced, the two product coefficients have the same imaginary part. Hence the transverse sums of $O(v)$ vanish in both orbits. Using $\Delta_k=4a_k^2$, its raw imbalances are $-a_k v-M_\ell v$, and its differences are $\epsilon_k b_k v$.

The spin direction has no component on the two corrected imbalance coordinates along $e_1$ in orbit $1$ and $e_2$ in orbit $2$. Project $O$ onto these two remaining coordinates after correcting by the $A_k$ maps. With $t=b_2/b_1\ne0$, its off-diagonal coefficients in the output basis $(e_1,e_2)$ are
$$
-\eta_2+2t\zeta_1,qquad -\eta_1-2\zeta_2/t.
$$
They can vanish together only if $\zeta_1\zeta_2=-\eta_1\eta_2/4$.

Combining the counts from Sections 2 and 3 gives $15+44+28+6+4+\operatorname{rank}\mathcal B+1$ independent directions. When $\mathcal B$ has rank four this is $102$. When $\mathcal B$ has rank three it is $101$, but at least one displayed $O$ projection is nonzero in that case, so the rank is still at least $102$. Rank at least $103$ gives the desired learning-coefficient bound directly. It remains to treat points of rank exactly $102$.

Vary the split of the auxiliary coefficients in one orbit by writing $w_{k,1}=\theta w_k$, $w_{k,2}=(1-\theta)w_k$, and holding $w_k,N_k$ and $D=d_{k,1}-d_{k,2}$ fixed. Set $d_{k,1}=(1-\theta)D$, $d_{k,2}=-\theta D$. This is an exact analytic family: the mixed and doubled products are unchanged, the fundamental terms keep their weighted values, and the constant neuron compensates the changed constant term. Along this family $\eta_k$ stays fixed and
$$
\zeta_k=\theta(1-\theta)w_k D/N_k.
$$

If $\mathcal B$ has rank four and the full Jacobian has rank $102$, both off-diagonal $O$ coefficients above must vanish. Their product condition implies that $\zeta_1\zeta_2$ and $\eta_1\eta_2$ have opposite signs. In particular at least one split parameter is not $1/2$, because at $\theta=1/2$ the ratio $\zeta_k/\eta_k= w_k^2/(4N_k^2)$ is positive. Change that split. The corresponding off-diagonal $O$ coefficient has nonzero derivative.

To obtain a normal Hessian from this coefficient, use the smooth family of $102$ independent image directions counted before $O$. On the pure sector first remove the $A_k$ differences, then use the full-rank $B_k$ sum directions, then remove the spin line. The selected corrected imbalance coefficient defines a smooth family of linear tests annihilating those $102$ directions. Extend the tests to the full function space by first removing the independent mixed and projected scalar directions. At the original point a chosen $O$ image is in their span because the full rank is $102$. Subtract the same linear combination of their smooth parameter representatives, so the resulting variation is a right-null vector at that point. Its tested derivative is still the derivative of the displayed coefficient, and is nonzero.

If $\mathcal B$ has rank three and the full rank is $102$, use instead the missing transverse-sum test. The auxiliary and spin directions have identically zero transverse sums in these coordinates after restriction to the pure sector. The variation $O$ also has identically zero transverse sums on this fixed-amplitude exact family. On the $B_k$ directions the determinant has a simple zero under variation of a split with $\theta\ne1/2$: its vanishing condition is $\zeta_1\zeta_2=-\eta_1\eta_2$, each $\zeta_k$ is nonzero there, and one has nonzero split derivative by the same opposite-sign argument. Choose a smooth test killing three independent sum directions. The derivative on a kernel combination of the $B_k$ is nonzero. Cancel its initial image by subtracting parameter representatives for the other independent image directions, including one $O$ direction. The resulting right-null vector has a nonzero tested derivative as before.

In either case the derivative of a right-null variation in an exact-family tangent gives a nonzero normal Hessian entry, by the [same differentiation argument as in the uncoupled case](UNCOUPLED-FOURIER-LEARNING-COEFFICIENT.md#2-the-normal-derivative-of-each-landing). The normal Hessian on the exact-family tangent squared is zero, so the restriction to these two directions has rank two. The [quadratic-strip estimate](SINGLE-FREQUENCY-RANK-COUNTEREXAMPLE.md#a-quadratic-normal-obstruction-at-the-rank-102-fit) then gives $\lambda\ge102/2+1/2$.

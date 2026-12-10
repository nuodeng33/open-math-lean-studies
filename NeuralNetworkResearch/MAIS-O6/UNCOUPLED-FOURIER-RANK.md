# Exact Jacobian rank for the uncoupled two-orbit stratum

Consider order five and width nine. Suppose both nonzero real frequency orbits have four neurons each, the ninth has constant preactivation, and the four columns in each orbit span precisely its corresponding target output plane. Call these planes $E_1,E_2$. The [occupancy proof](SINGLE-FREQUENCY-OCCUPANCY.md) describes why this is one of the possible width-nine cases. Its other cases are outside the scope of this calculation.

For orbit $k$, let $r_k$ be the dimension of the span of its four mixed products $x_j y_j^\top$, where $x_j,y_j\in\mathbb R^2$ are the left and right Fourier coefficients. The proof below defines a count $C\in\{0,1,2\}$ of when a mixed-null pure axis term lies in an opposite-orbit mean plane. On this stratum the exact rank is
$$
\operatorname{rank}J=97+r_1+r_2-C\ge101.
$$
The [explicit rank-$101$ fit](SINGLE-FREQUENCY-RANK-COUNTEREXAMPLE.md#an-exact-fit-of-rank-101) attains this bound. This rank formula alone supplies no uniform learning-coefficient bound for the stratum.

## Paired structure

Every nonconstant pure Fourier term in each output plane vanishes, since the inputs belonging to the other orbit contribute to its own, disjoint plane. The [clean four-unit lemma](SINGLE-FREQUENCY-OCCUPANCY.md#a-clean-four-unit-block) therefore forces two output-line pairs in each orbit and zero preactivation constants on all eight nonconstant neurons. For any one pair, the scalar slice that keeps that pair has nonzero mixed target of rank two. Consequently the two left vectors are independent, as are the two right vectors.

The doubled pure harmonics on either side vanish for this scalar slice. If its scalar pair weights are $v_1,v_2$ and its left vectors are $x_1,x_2$, this means $v_1 x_1 x_1^\top+v_2 x_2 x_2^\top$ is scalar. Independence of $x_1,x_2$ shows that the scalar is nonzero and that both weights have its sign. The two vectors are orthogonal with equal weighted squared lengths. The right side gives the same assertion. Use the per-unit rescalings of the [rotation proof](SINGLE-FREQUENCY-RANK-COUNTEREXAMPLE.md#exact-rank-verification) to make both output columns in a pair identical. Its left vectors are then an orthonormal basis times a positive scalar, and likewise for the right vectors. The map sending each left vector to its right counterpart is consequently $sF$, with $s>0$ and $F$ an orthogonal matrix. In the common real Fourier basis, the mixed target is symmetric trace-free, so $F$ is a reflection. The two pairs in an orbit have nonproportional reflection matrices, because their scalar mixed target slices are independent.

The output column of the constant unit has a nonzero constant output component, by exactness and the absence of constant components in $E_1,E_2$. Use it as the third summand in a direct-sum output basis. Within each $E_k$, use the two distinct output lines as basis vectors. Each input derivative lives in just one of the resulting five scalar channels. The five output-column derivative blocks can vary independently in these coordinates. Hence the rank is the sum of the five scalar ranks.

## One nonconstant scalar output channel

Fix a scalar channel associated with one pair in orbit $k$, and write $\ell$ for the other orbit.

The eight input derivatives obtained by perturbing this pair's left or right tables in orbit $\ell$ have independent projections into the two off-diagonal mixed Fourier blocks. In the left block independence follows because the two original right vectors form a basis, and the right block works by exchanging sides. All other parameter derivatives in this scalar channel vanish in the off-diagonal mixed blocks. This contributes exactly eight ranks, with no residual directions left by these derivatives.

Next take the input perturbations in the original orbit, the hidden constants for this pair, and a constant function from the output-column derivative of the constant unit. The quadratic part of the input perturbations consists of forms
$$
\ell_1 m_1+\ell_2 m_2,
$$
where $\ell_1,\ell_2$ are the pair's two linear preactivations and the $m_i$ are arbitrary linear forms in the four original-orbit left and right variables. Call the common zero plane of the $\ell_i$ by $L$. These quadratic forms are exactly the seven-dimensional subspace of forms vanishing on $L$. The plane $L$ is the graph of a nonzero scalar times an orthogonal matrix. On it the restrictions of the left and right squared-length forms are positive multiples of the same radial form.

In the formal span of pure quadratics and constants on these four variables, evaluation on the input grid kills precisely the two identities that the squared lengths of a frequency's cosine-sine vectors on each side equal one. Indeed within that evaluation the nonconstant pure squared functions have frequency $2k$, each with two independent coordinates; the four mixed products belong to $k\times k$. Thus after adding the constant, the dimension of evaluated quadratic directions is seven. For this count, the original span has dimension eight and its intersection with the two identities has dimension one, since their homogeneous restrictions to $L$ span the same nonzero radial line. The hidden constant perturbations contribute a separate two-dimensional space of pure fundamentals in the original frequency $k$. This space is the graph of the pair's relative map $sF$ from left to right and is called its mean plane. In total these derivatives contribute another nine ranks.

The output derivatives of the two neurons in the other pair of the same orbit contribute exactly one further rank. Restrict their univariate preactivation forms to $L$. Because the difference of two positive multiples of distinct reflection matrices in dimension two is a nonzero scalar times an orthogonal matrix, these two restrictions are orthogonal and have the same nonzero norm. Each square is nonradial, so it cannot be absorbed in the seven quadratic directions and the constant. Their sum is radial on $L$ and therefore can be absorbed, modulo the squared-length identities and the constant. This proves the asserted rank increment. A total of $8+9+1=18$ ranks in the scalar channel have now been accounted for.

Finally the output derivatives of the four other-orbit squares contribute $r_\ell$ ranks in their mixed block. If $r_\ell=4$, there is no remaining derivative. If $r_\ell=3$, there is a one-dimensional space of combinations with zero mixed block. Its pure term is nonzero. To prove this, the coefficients of such a combination must sum to zero inside each normalized pair, since the two pair sums have independent projections to the trace-free mixed plane. Consequently its summed left trace and right trace are both zero. If both its pure doubled terms also vanished, its full quadratic form would vanish. The four preactivation forms of orbit $\ell$ are independent by the rank-four congruence argument of the clean-block lemma, so this cannot happen for a nonzero combination.

The resulting nonzero univariate term has input frequency $2\ell$, which equals orbit $k$ up to conjugation. It adds one rank in the current scalar channel unless it belongs to its mean plane. This is the only possible further rank contribution in that channel. The two mean planes of orbit $k$ have zero intersection because their generating relative maps differ by an invertible matrix. Hence this one univariate term can lie in at most one of the two mean planes. Count such a landing once when it occurs, and sum over the two orbits to obtain $C$.

## Summing the five channels

In the constant unit's output channel, its input derivatives generate all nine additive directions including the constant. The output derivatives of the other neurons add precisely $r_1+r_2$ ranks after quotient by these additive directions, because their two remaining mixed blocks are disjoint.

The two scalar channels in $E_k$ give rank $44$ when $r_\ell=4$, and $44$ minus the landing count from orbit $\ell$ when $r_\ell=3$. Adding the constant-unit output channel gives $9+r_1+r_2+88-C$ as asserted. Since $r_1,r_2\ge3$ and $C\le2$, the rank cannot be below $101$ on this stratum.

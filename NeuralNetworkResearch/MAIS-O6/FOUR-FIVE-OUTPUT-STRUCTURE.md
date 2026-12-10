# The four–five allocation with no constant unit

At order five, consider a single-frequency exact fit with four active units in orbit $A$, five active units in orbit $B$, and no unit with two constant tables. Let $U_A,U_B$ be the output spans, $E_A,E_B$ the two-dimensional target planes, and $I=U_A\cap U_B$.

- The only possible output dimensions are $(3,3)$ and $(3,4)$. In the $(3,3)$ case, $\operatorname{rank}J\ge103$ and hence $\lambda\ge103/2$.
- In the $(3,4)$ case, $I$ is a plane and $E_A\cap I$ is a line. The quadratic form in the sole quotient channel of orbit $A$ has rank two. Both the injective and noninjective \(B\) mixed quotients satisfy $\operatorname{rank}J\ge103$ and $\lambda\ge103/2$.

We use the [frequency coordinates and clean four-unit lemma](SINGLE-FREQUENCY-OCCUPANCY.md#frequency-blocks), and the [scalar-channel rank calculation](UNCOUPLED-FOURIER-RANK.md#one-nonconstant-scalar-output-channel). All nine individual square tables are independent by the occupancy proof.

## Clean five-unit blocks

For an orbit whose pure doubled terms vanish, use normalized real harmonic coordinates on each input side. For a scalar output functional $f$, set $\nu_j=f(V_j)$ and let $Z$ be the matrix of harmonic coefficient rows $Z_j=(x_j,y_j)$. In the formal degree-two polynomials before evaluation on the grid,
$$
Z^\top\operatorname{diag}(\nu)Z
 = \begin{pmatrix}\alpha(f)I_2&T(f)\\T(f)^\top&\beta(f)I_2\end{pmatrix},
\qquad T(f)=\begin{pmatrix}u&v\\v&-u\end{pmatrix}.
$$
Its determinant is $Q(f)^2$, where
$$
Q=\alpha\beta-u^2-v^2=s^2-t^2-u^2-v^2,\qquad
s=(\alpha+\beta)/2,\quad t=(\alpha-\beta)/2.
$$
If the mixed target plane survives projection to the output space in question, then $u,v$ are independent. The polynomial $Q$ cannot vanish identically since a product of real linear forms cannot equal the sum of squares of two independent real linear forms. Consequently $Z$ has rank four.

For a five-unit block of this form, we use three facts.

1. **Output span of dimension three.** Suppose that $\alpha$ or $\beta$ does not vanish on the annihilator of the target plane. The map $f\mapsto(s,t,u,v)$ is injective on this three-dimensional output dual. On the kernel of $s$, the restriction of $Q$ is negative definite, so no projective line lies in $Q=0$. At the intersection of distinct output-weight projective lines $\nu_i=\nu_j=0$, the quadratic form has rank at most three and therefore $Q=0$. Among four distinct lines that are not all concurrent, some line meets the other three at distinct points. This is impossible because it would have three zeros of a quadratic that does not vanish identically on the line. Thus there are at most three different output directions, since concurrence of all lines would also give output span at most two. There are exactly three independent directions, at least one with a single nonzero projected column among at most five columns. Isolate it with a scalar functional. Its left and right pure doubled terms vanish individually, so the rank-one outer products on each side must be scalar. Both centered tables must be zero.
2. **The other dimension-three case.** If both $\alpha,\beta$ vanish on the target annihilator, take a functional $f_0$ on that line. Its harmonic quadratic form is zero. If its fundamental terms vanish and the channel gives a nonzero constant, then all of that constant comes from $d^\top\operatorname{diag}(\nu)d$, where $d$ is the vector of unit DC offsets. Since $Z^\top\operatorname{diag}(\nu)d=0$, the vector $d$ cannot be in the column span of $Z$. The matrix $[Z,d]$ is invertible, and its congruence with $\operatorname{diag}(\nu)$ has rank one. Exactly one output weight is nonzero. Its two centered tables must be zero.
3. **Output span of dimension four.** Let $L:f\mapsto(s,t,u,v)$. Any two independent output weights have a common kernel of dimension two, on which $Q$ vanishes since at least two of the five summands disappear. The quadratic form $s^2-t^2-u^2-v^2$ has maximal totally isotropic dimension one. Thus $\operatorname{rank}L=4$ is impossible. If $\operatorname{rank}L=3$, each such common kernel contains the fixed line $\ker L$. Every output weight therefore vanishes on that line, again impossible. If $\operatorname{rank}L=2$, the two-dimensional target annihilator gives a two-dimensional space of weights with $Z^\top\operatorname{diag}(\nu)Z=0$. For a diagonal form on $\mathbb R^5$ with support of size $h$, its maximal totally isotropic dimension is at most $5-h+\lfloor h/2\rfloor$. The columns of $Z$ span a four-dimensional totally isotropic subspace, so each $\nu$ has support at most two. A generic vector in the two-dimensional weight space is nonzero throughout its collective support. The entire space is therefore supported on at most two coordinates and contains a vector supported at just one coordinate. This forces that unit's centered tables to vanish. Hence a clean doubled five-unit block of output dimension four, with its target plane intact, requires a constant unit.

## Output dimensions and the intersection line

The full target spans the output space, so $U_A+U_B=\mathbb R^5$. Their dimensions are bounded by three and four respectively. All nonconstant pure terms lie in $I$, since the fundamental of one orbit cancels the doubled pure contribution of the other. If $I=0$, the clean four-unit lemma gives $U_A=E_A$. The clean five-unit block has dimension three and must furnish a nonzero constant in its target-annihilating channel. Facts 1 and 2 force a constant unit. If the dimensions are $(2,4)$, then $U_A=E_A$ and $I\subset E_A$ is a line. The five-unit block modulo $I$ has output dimension three and is clean, with its two-dimensional target preserved. It provides a nonzero constant in the target-annihilating channel, since all of $U_A$ lies in the nonconstant output space. The same argument excludes this case.

Now let $\dim U_A=3$ and $\dim I=1$. The mixed rank of orbit $A$ is three. The annihilator of its mixed span is an invertible matrix $\alpha I_2+\beta J$, where $J$ is the quarter-turn. A common right rotation makes $y_j=r_j x_j$ for double-sided units and preserves the mixed target plane. The output-column map on $\mathbb R^4$ has a one-dimensional kernel, generated by the nonzero mixed trace row $h=(x_j\cdot y_j)_j$. The real rows of $x_j^2,y_j^2,d_jx_j,d_jy_j$, where complex squares encode doubled harmonics, all lie in the two-dimensional preimage of $I$. The two real rows of $x_j^2$ are independent. Otherwise all nonzero $x_j$ would lie in two orthogonal directions and the mixed rank would be at most two. Thus
$$
y_j^2=Mx_j^2,\qquad d_jx_j=Nx_j^2,\qquad h_j=L(x_j^2)
$$
for fixed real linear maps $M,N,L$, with $L$ scalar-valued. A column with $x_j=0$ then has $y_j=0$ and is excluded. Put $e_j=x_j^2/\|x_j\|^2$. The equations give
$$
r_j=L(e_j),\qquad Me_j=L(e_j)^2e_j.
$$
These equations include one-sided units with $y_j=0$ by taking $r_j=0$. There are at most two projective directions for the $e_j$, by the eigenspaces of $M$ if it is nonscalar. In the scalar case the condition fixes $|L(e_j)|$ and gives at most two projective directions on the unit circle; $L=0$ would make the mixed target zero. Both directions have nonzero $r_j$ to furnish a two-dimensional mixed target.

For any fixed signed $e_j$, the ratio $r_j$ is fixed and the equation $d_jx_j=Nx_j^2$ makes $d_j$ scale with the signed $x_j$. Two columns with the same signed direction would therefore have proportional preactivations, contrary to independence of their squares. All four signed directions occur. Within each projective direction, opposite signs give orthogonal $x_j$ directions, so their equations for $N$ force $d_j=0$. In each of the two resulting pairs the DC coefficient is proportional to its trace-free mixed output vector. In fact both are sums of the two output columns with weights proportional to $\|x_j\|^2$, since $r_j$ reverses sign and the signed square direction also reverses sign. Hence the constant output of orbit $A$ lies in $E_A$.

## Dimensions three plus three

If $I\subset E_A$, then $U_B=E_B+I$ has zero constant projection, and orbit $A$ cannot furnish the missing constant either. If $I\subset E_B$, the doubled terms of $B$ vanish before projection because orbit $A$ has zero fundamental. Then the target-annihilating channel of $B$ also has zero fundamental and a nonzero constant. Facts 1 and 2 force a constant unit.

Thus $I$ lies outside both target planes and carries a nonzero constant projection. The doubled terms of $B$ still vanish. Fact 1 implies that $\alpha,\beta$ vanish on the annihilator of $E_B$. Take $f_0$ there and set $\nu_j=f_0(V_j)$. As in fact 3, $Z^\top\operatorname{diag}(\nu)Z=0$ and $\operatorname{rank}Z=4$ force at most two nonzero weights. Support one would give a constant unit. With support two the weights have opposite signs and the two harmonic preactivations are proportional. By gauge changes, normalize them to the same harmonic preactivation $Z_0$, with opposite $I$-coefficients on their readouts. Their full preactivations are $Z_0+d_1,Z_0+d_2$, where $d_1\ne d_2$ by square independence and $d_1+d_2\ne0$ by the nonzero constant in channel $f_0$.

In the projection into $E_B$, merge the two copies of $Z_0$ for the quadratic and mixed terms. The four resulting harmonic rows are independent because the original $Z$ has rank four. The projected block is clean for doubled terms, so these rows form two pairs by the clean four-unit lemma. Their independence and vanishing projected fundamentals imply that the other three means are zero and that $d_1V'_1+d_2V'_2=0$, where $V'_1,V'_2$ are the projections of the two duplicate readouts. Their sum is nonzero by the clean four-unit lemma. Since $d_1\ne d_2$, they are on the same output line $S$. Let $W$ be the other harmonic preactivation in the receiving pair, and $M_0,N_0$ the two preactivations in the nonreceiving pair. We use the orthogonal-pair normalization from the uncoupled rank proof, scaling both duplicate units together.

In orbit $A$, work with the two normalized pairs after projection along $I$. The $I$-weights are mixed-null, and are opposite and nonzero within each pair, as in [one-sided coupling](ONE-SIDED-FOURIER-COUPLING.md#1-the-only-possible-one-sided-coupling). Their nonzero pure term is a multiple of $Z_0$, since it cancels the two $B$ duplicates' fundamental in $I$. The difference of the duplicates' squares has nonzero constant $d_1^2-d_2^2$ plus a multiple of $Z_0$. Hence the span of all nine squares contains both $1$ and $Z_0$.

### Rank for dimensions three plus three

Use as output channels the two projected pair directions of orbit $A$, the nonreceiving direction of orbit $B$, and the two-dimensional space $S+I$. An input perturbation of an $A$ pair may leak into $I$, which we handle by counting the projected ranks first.

The two projected $A$ channels give at least $36+2r_B+\mathbf 1_{r_B=3}$ ranks, where $r_B=3$ or $4$ is the mixed rank of the effective $B$ block. In each projected channel the homogeneous pair yields eight off-diagonal mixed ranks, nine within-orbit ranks including the available constant, and one from the other pair's square. The four distinct $B$ harmonic squares supply $r_B$ diagonal mixed ranks. If $r_B=3$, their mixed-null combination gives a nonzero pure doubled term which is in at most one of the two $A$ mean planes. The duplicate offsets affect only the fundamental of $B$ and the constant, so do not remove the independent rank in the other $A$ channel. The $B$ nonreceiving channel gives at least 22 ranks. Here the homogeneous pair and one receiving square give 18, with three further $A$ mixed ranks and one pure mixed-null direction. That pure term lies in the receiving mean plane, which intersects the nonreceiving mean plane trivially. It cannot be absorbed by a receiving square because of that square's nonradial quadratic restriction to the nonreceiving pair's zero plane. The directions for this channel are supported on it.

For $S+I$, also use $S$ to denote the nonzero output column of the normalized partner $W$. Write the two duplicate output columns as $C_1=\gamma S+\widetilde I,\ C_2=(1-\gamma)S-\widetilde I$, where $\widetilde I\ne0$ lies on $I$. The columns $C_1,C_2$ are a basis with $S=C_1+C_2$. Arbitrary output perturbations in these two channels give 18 ranks from their two independent copies of the nine square tables. The three receiving units add 12 ranks via their off-diagonal mixed blocks. For each block, the harmonic vector of $W$ occurs in both channels and the harmonic vector of $Z_0$ occurs independently in each. Since these two vectors form a basis on each side of the input, the corresponding input perturbations are independent.

In one scalar channel, let $T_B$ be the 13-dimensional function space of the constant, four pure fundamentals of $B$, four pure doubled harmonics of $B$, and four $B$ mixed products. Let $S_0$ be the intersection of $T_B$ with the span of the nine square tables. Projection of the square-table span onto the $A$ mixed block has rank three. Its kernel is exactly $S_0$, since the only square-table frequencies outside $T_B$ are the $A$ mixed frequencies. Thus $S_0$ has dimension six. Its basis is
$$
1,\quad Z_0,\quad Z_0^2,\quad W^2,\quad M_0^2,\quad N_0^2 .
$$
Indeed the first two were recovered above, and subtracting $2d_i Z_0+d_i^2$ from a duplicate square recovers $Z_0^2$. The other three are original squares. Conversely the only possible contribution of an $A$ square combination to $S_0$ is the mixed-null pure vector proportional to $Z_0$, so the displayed vectors span. Evaluation on the grid identifies the formal polynomials of degree at most two in the four harmonic coordinates of $B$ only by the two squared-length identities, which have no linear part.

If both $d_i\ne0$, in channel $C_i$ the functions $(Z_0+d_i)h$ for arbitrary affine $h$ add three ranks modulo $S_0$. Comparing linear terms forces the homogeneous part of $h$ to be proportional to $Z_0$ if $(Z_0+d_i)h\in S_0$. The two choices $h=1,Z_0$ indeed lie in this kernel, so the five-dimensional affine space gives three ranks. Both duplicates together add six. The offset variation of $W$ contributes $S\,W$, which adds one more rank. To verify independence, suppose that $W=(Z_0+d_i)h$ modulo $S_0$ in a scalar channel. Comparing linear terms forces $h_{\mathrm{lin}}=W/d_i+\kappa Z_0$, so $Z_0W$ must lie in the span of the four harmonic squares and the two radial squared-length forms before evaluation. Restrict this claimed identity to the plane $Z_0=W=0$. The two radial forms restrict to multiples of the same radial form, and the restrictions of $M_0,N_0$ are orthogonal with equal nonzero norm, by the reflection-difference argument in the uncoupled rank proof. The coefficients of $M_0^2,N_0^2$ must therefore agree. Their sum has mixed part entirely in the trace-free target plane. The complementary mixed part of $Z_0W$ is nonzero and perpendicular to the complementary mixed part of $Z_0^2-W^2$, while the radial forms have no mixed part. This contradicts the claimed identity.

If $d_i=0$ for one duplicate, project onto its output channel along the other duplicate's channel. The homogeneous pair $Z_0,W$, adding the available constant, gives nine directions in $T_B$. A square from the opposite pair adds one, so the sum of the projected directions with $S_0$ has dimension at least ten. This adds at least four ranks modulo $S_0$. The other duplicate, which has nonzero offset, adds three in its separate channel by the preceding affine argument. Hence the within-orbit variations add at least seven in both cases.

Finally, an infinitesimal rotation of the two preactivations of a normalized $A$ pair contributes only to $I$, because the projected readouts in that pair coincide. In the $A$ mixed block it gives the complementary direction perpendicular to the common complementary direction of the square-table mixed span. This is the rotation calculation for [one-sided coupling](ONE-SIDED-FOURIER-COUPLING.md#3-extra-affine-directions-in-the-receiving-channel). The previously counted $S+I$ input directions all came from orbit $B$ and have no $A$ mixed component. Thus this rotation adds one rank. The joint channel contributes at least $18+12+7+1=38$, giving total rank at least $43+22+38=103$.

## Necessary conditions in dimensions three plus four

Now $I$ is a plane, $U_A/I$ is a line, and both orbits have mixed rank three. Let $f$ be a nonzero scalar functional on $U_A$ vanishing on $I$. If its clean quadratic matrix were invertible, its four harmonic rows would form a basis and its four weights $\nu_j$ would all be nonzero. The vanishing of its fundamentals, $Z^\top\operatorname{diag}(\nu)d=0$, would force $d=0$. All doubled terms of $B$ would then vanish before projection, contradicting the dimension-four clean five-unit fact. The quotient quadratic form of $A$ is therefore singular.

If $E_A\subset I$, then $U_B=E_A+E_B$ and the $A$ quotient gives a nonzero constant. Its harmonic quadratic matrix is $\operatorname{diag}(\alpha I_2,\beta I_2)$ and is singular. If it has rank two, one side gives a definite two-plane in the weighted coordinate space on the support of $\nu$. The other side is totally isotropic in its orthogonal complement. With all four weights nonzero, that side has rank at most one and mixed rank is at most two. With at most three nonzero weights, that side vanishes on their support, leaving at most two double-sided units. Both possibilities contradict mixed rank three.

If the harmonic quadratic form is zero, write $h$ for the support size of $\nu$. For $h=3$, the harmonic columns on the support have rank at most one by total isotropy. Even after adding the remaining unit the mixed rank is at most two. For $h=4$, mixed rank three forces the harmonic columns to span a maximal isotropic two-plane. With $h=2$, they span a maximal isotropic line since rank zero there would give a constant unit. In both cases the weighted orthogonal complement equals the isotropic space itself. The vanishing fundamentals force the restriction of $d$ to lie in that space. Then $d^\top\operatorname{diag}(\nu)d=0$ and the quotient constant is zero. Support one forces a constant unit. This rules out $E_A\subset I$.

Thus the projected mixed tensor is nonzero and the singular clean quadratic has rank two. Its two left harmonic columns span a definite plane in the weighted coordinate space on the support of $\nu$. Subtract the reflected multiple of the left columns prescribed by the mixed block from the right harmonic columns. The difference is totally isotropic and lies in the orthogonal complement of the definite plane. With at most three nonzero weights it vanishes on the support. After the common right rotation that makes the original left and right unit vectors collinear, the supported rows then lie in the two eigendirections of a reflection. With all four weights nonzero the difference has rank at most one. Rank zero would give mixed rank at most two. Thus the difference has rank one, the weight signature is $(3,1)$ or $(1,3)$, and $Z$ has rank three. Its weighted orthogonal complement is precisely the isotropic line spanned by the difference, and contains $d$ by vanishing fundamentals.

If exactly three quotient weights are nonzero, the three supported rows occupy both reflection eigendirections. Exactly one direction is repeated. The unsupported unit must be double-sided with a different direction for the mixed span to have dimension three. The symmetric off-diagonal mixed coordinate in those eigendirections therefore comes only from the fourth unit. Its output column belongs to $E_A\cap I$.

If a quotient functional of the five-unit block gives an invertible harmonic quadratic matrix, then its five full affine preactivations are linearly independent in the formal five-dimensional space of constants and fundamental harmonics. This applies whenever $E_B$ projects injectively to $U_B/I$, by the nonvanishing determinant argument. Indeed invertibility gives $\operatorname{rank}Z_B=4$. If $d_B\in\operatorname{im} Z_B$, the projected fundamental identity forces $d_B=0$. Then the doubled terms in the four-unit block vanish even before projecting, contrary to its output dimension three and the clean four-unit lemma. Hence $d_B\notin\operatorname{im} Z_B$ and $[Z_B,d_B]$ is invertible. In this situation the projected fundamental identities also imply $d_j\pi(V_j)=k_jv$ for a fixed vector $v$ in the two-dimensional quotient and a fixed generator $k$ of $\ker Z_B^\top$, where $\pi$ denotes projection along $I$.

The sections below establish the rank bound for both projections of the mixed target plane of \(B\) modulo \(I\).


### Off-diagonal mixed directions in dimensions three plus four

For $i=A,B$, let $O_i^x\subseteq U_i\otimes\mathbb R^2$ be the span of the tensors $V_j\otimes x_j$ in that orbit and use $O_i^y$ for the other side. Its dimension is the number $n_i^x$ of nonzero $x_j$. In fact the output map of each orbit has a one-dimensional kernel generated by its mixed trace row $h$, since its mixed rank is three and a common right rotation makes each double-sided $y_j$ collinear with $x_j$. A dependence among the tensors would give $t_jx_j=h_j\eta$ with a fixed vector $\eta$. If $\eta\ne0$, all double-sided $x_j$ would be collinear, contradicting mixed rank three. If $\eta=0$, all the coefficients on nonzero $x_j$ vanish.

Let $P_i^x=O_i^x\cap(I\otimes\mathbb R^2)$ and similarly for $y$. In orbit $A$, the clean quotient slice has nonzero radial blocks on both sides, so $\dim P_A^x=n_A^x-2\le2$. In orbit $B$, if $E_B$ projects injectively to $U_B/I$, the mixed tensor sliced in $y$ gives a two-dimensional plane of invertible $2\times2$ matrices together with zero. Its plane is contained in the span of the projected simple tensors $V_j\otimes x_j$, so at least three of those directions are required. If $E_B$ projects to a line, this same mixed flattening has image equal to that line tensored with $\mathbb R^2$. If $n_B^x=5$, some nonzero simple tensor has output outside the line because the projected output span is two-dimensional. Thus the projected simple tensor span has dimension at least three when $n_B^x=5$, and at least two otherwise. In all cases $\dim P_B^x\le2$. The same bounds hold for the other side.

Consider the intersection of the tensor extensions of one $P_A$ and one $P_B$ in $I\otimes\mathbb R^2_A\otimes\mathbb R^2_B$. If one dimension is at most one, the intersection has dimension at most two. If both are two-dimensional and admit invertible scalar projections from $I$ onto the input coordinate plane, one scalar functional can serve for both since invertibility is a nonempty open polynomial condition for each. In coordinates on $I$ each subspace is then a graph, with matrices $C,D$. The intersection is described by $CX=XD^\top$ for a $2\times2$ matrix $X$. If either $C$ or $D$ is nonscalar, a cyclic vector on that side shows the solution space has dimension at most two. If both are scalar, the intersection can exceed two only when both subspaces have the same output line as a tensor factor. Finally, if a two-dimensional subspace has no invertible scalar projection, view a basis as two maps from $I^*$ to the corresponding input plane. Their values at each input are parallel. If one of the maps is invertible this forces the two maps to be proportional, which is impossible. They therefore both have rank one and must have the same image line, since otherwise a generic input gives two independent values. The subspace is $I$ tensored with this input line. Its tensor extension meets the other one's in dimension at most two.

The exceptional possibility $P_A^x=L\otimes\mathbb R^2_A$ for an output line $L\subset I$ cannot occur. Such equality requires $n_A^x=4$. Let $f$ be an output functional on $U_A$ vanishing on $L$ and independent of the quotient functional $\nu_j=\nu(V_j)$. Factoring through the quotient projection of $O_A^x$ gives $f(V_j)x_j=C\nu_jx_j$ for a $2\times2$ matrix $C$ and all $j$. When all four quotient weights are nonzero, the $x_j$ must have at least three projective directions since the mixed rank is three. Thus $C$ is scalar and $f$ is proportional to $\nu$, a contradiction. If three quotient weights are nonzero, their three harmonic rows occupy the two reflection eigendirections and exactly one direction occurs twice. Label the duplicated direction by units 1 and 2, the other supported direction by unit 3, and the zero quotient weight by unit 4. Unit 4 must be double-sided to have mixed rank three. Thus $f(V_4)=0$ and $f(V_1)/\nu_1=f(V_2)/\nu_2$. These conditions are independent because $V_1,V_2,V_4$ are independent, the mixed trace kernel having a nonzero coefficient at unit 3. They again force $f$ proportional to $\nu$. If just two quotient weights are nonzero, their vectors $x_j$ are independent by the radial block. Then $P_A^x$ is generated by the two unsupported simple tensors. Their output columns cannot be proportional because no output-column relation has support two. This rules out an output line tensor factor. The same argument works for $P_A^y$.

In the $A$-left by $B$-right mixed block the two sets of perturbations have spans $O_A^x\otimes\mathbb R^2_B$ and $O_B^y\otimes\mathbb R^2_A$. Their intersection is controlled by the $P_i$ just considered, and contributes at most two dimensions. The analogous statement holds in the other off-diagonal block. The total rank in these two blocks is therefore at least
$$
2(n_A^x+n_A^y+n_B^x+n_B^y)-4.
$$
In particular it is at least 32 if every unit is double-sided. Separately, the two diagonal mixed blocks have one additional skew coordinate after the respective right rotations. The nine square tables have zero projection to those two coordinates. Each nonconstant unit has at least one nonzero harmonic input vector, so varying the opposite input vector in its own orbit generates its output column in the corresponding skew coordinate. This adds $\dim U_A+\dim U_B=7$ ranks independently of the off-diagonal blocks and output-column directions. Thus the double-sided case has rank at least $45+32+7=84$ from these directions. A lower bound on the remaining additive directions is needed.

### Two support-two branches with a split five-unit block

Assume that the $A$ quotient functional has support two, that
$E_B$ projects injectively modulo $I$, and that the projected
$B$ block has a split pair with both duplicate readouts nonzero
in the quotient. We prove $\operatorname{rank}J\ge103$ in either
of the following configurations. The $A$ doubled-output line is
outside $E_A$, or the two unsupported $A$ harmonic forms are
proportional. In both cases $\lambda\ge103/2$.

Use $e$ for a generator of the $B$ fundamental output line,
which is also the $A$ doubled-output line. In $B$, call the
receiving forms $z+a,z+b,w$ and the nonreceiving forms $m,n$.
The split pair has $a,b\ne0,\ a\ne b$. Normalize the effective
two pairs by their left lengths as in the split-pair calculation
for the [three-unit line branch](THREE-UNIT-FOURIER-COUPLING.md#learning-coefficient-bound-for-the-split-pair-line-branch).
Use readout directions $S,T$ in $E_B$ for the two projected pairs.
The two pair mixed sums have independent directions in the
trace-free target plane. Since the four effective mixed
matrices have rank three, their mixed-null relation consists
of opposite coefficients inside both pairs, with a nonzero
coefficient in each. Thus the five actual readouts have the form
\[
 C_1,C_2,S-K,T+K',T-K',
 \qquad C_1+C_2=S+K,\qquad K'=-\frac{\sigma}{\rho}K
\]
in reflected coordinates where the pairs have signed ratios
$\sigma,-\sigma$ and $\rho,-\rho$. Here $K,K'\in I$,
and $aC_1+bC_2$ is a nonzero multiple of $e$. Write
$C_i/c_i=S+K+\beta_i e$, where $\pi(C_i)=c_i S$.
The equations $c_1+c_2=1$ and $ac_1+bc_2=0$ show that
$\beta_1\ne\beta_2$. The span $U_B$ has dimension four, so
$K$ and $e$ are independent. The $B$ doubled terms are on
$\mathbb R K$ and nonzero. Indeed the normalized homogeneous
mixed-null relation has left doubled code
$Q_0-(\sigma/\rho)Q_\vartheta$, using the first-axis codes of
the two pairs, and these two codes are independent. Exactness
therefore puts the nonzero $A$ fundamental terms on $\mathbb R K$.

In $A$ the supported pair is homogeneous and can be normalized
to $P=x_1+r y_1,\ Q=x_2-r y_2$. This follows from its clean
scalar quotient, whose mixed block has rank two, and from
vanishing quotient fundamentals. The two unsupported readouts
are independent in $I$. The output-column kernel of the
four-unit block is a line generated by its mixed trace row,
with at least three nonzero coordinates, so no two columns are
proportional.

**The doubled line is outside $E_A$.** Project $A$ along
$\mathbb R e$. The mixed target plane survives and the doubled
terms vanish. The clean four-unit lemma gives two normalized
orthogonal pairs. The supported slots form one pair, since the
support-two functional is constant up to the normalization
within a projected pair. The unsupported harmonic forms are
independent and their readouts in $I$ are independent. Since
their nonzero fundamental output has rank one, exactly one
unsupported offset is nonzero. Denote their forms by $u+d,v$,
with $d\ne0$. The readout of $u+d$ lies on $\mathbb R K$.
The normalized readouts of the unsupported pair coincide
modulo $\mathbb R e$, so the readout of $v$ has the same
nonzero $K$ component. In particular their left and right
input vectors are independent on each side.

**The unsupported harmonic forms are proportional.** Normalize
both forms to have homogeneous part $u$, absorbing scales
into their readouts. They are $u+d_3,u+d_4$, with $d_3\ne d_4$
by square independence. The direction $u$ is bilateral and
its projective left axis differs from both supported axes by
mixed rank three. Its effective readout, the sum of the two
unsupported readouts, is a nonzero vector on $\mathbb R e$.
Indeed this is the only direction contributing the nonprincipal
trace-free mixed coordinate, so its sum lies in $E_A\cap I$.
The difference of the supported pair readouts must lie on this
same line by the mixed trace equation. The nonzero $A$
fundamental function is a multiple of $u$, and the homogeneous
mixed equations are those of the triple $P,Q,u$ with ratios
$r,-r,t$ after the common right rotation.

#### Rank in the off-diagonal blocks and the projected channels

All units in these two configurations are bilateral. On each
side the $B$ simple tensor span has dimension five and its
projection modulo $I$ has dimension four. Its sole intersection
with $I$ tensored with the input side is the split difference
$\mathbb R e\otimes\mathbb R z_{\rm side}$. On the $A$ side the
simple tensor span has dimension four and its projection has
dimension two. Its $I$-supported tensor space is the span of the
two unsupported tensors.

When the doubled line is outside $E_A$, this last space
contains no nonzero tensor with output on $\mathbb R e$.
Indeed the two unsupported columns have nonzero $K$ components
and their side vectors are independent. Thus the two off-diagonal
blocks have no intersections between their $A$ and $B$ parts.
Their combined rank is $36$. In the proportional configuration
the $A$ supported tensor space in the kernel of projection is
$I\otimes\mathbb R u_{\rm side}$. Each off-diagonal block has
one intersection line, and the combined rank is $34$.

Let $D$ be the span of the nine squares. The projection of $D$
onto the two diagonal mixed blocks has rank six, so the pure
part of $D$ has dimension three. It is contained in
$\operatorname{span}\{1,u,z\}$. In fact the $A$ mixed-null
combination gives the pure doubled function $z$ and only
fundamentals along $u$ from its offsets, up to a constant. The
two $B$ mixed-null directions are the split square difference,
with fundamental $z$, and the normalized four-slot mixed-null
combination, whose doubled part is proportional to $u$ and
whose split offsets contribute only $z$ and a constant.
In the proportional $A$ configuration its mixed-null
combination is just the difference of the two unsupported
squares. Thus in both cases dimension three gives
$1,u,z\in D$.

Continue within the parameter kernel of the full off-diagonal
projection, and project output modulo $I$. The scalar $A$
channel has nine ranks from its own pair and the available
constant, two more from the unsupported squares, and three
from the $B$ diagonal mixed block. For the two square directions,
restrict to the supported pair's common zero plane. In the
outside-line case the unsupported homogeneous restrictions
are nonzero and orthogonal with equal norm. The square of $v$
has nonradial quadratic part there and that of $u+d$ adds a
nonzero linear part. In the proportional case $u$ restricts
nontrivially because its sides are collinear and it is not on a
principal axis of the reflection. The two distinct offsets
then give independent common nonradial quadratic and difference
linear terms. Thus the projected $A$ channel gives 14 ranks.

In the nonreceiving projected $B$ channel the same count gives
14. Its split squares have a common nonradial quadratic
restriction and their difference has a nonzero linear part
on the nonreceiving zero plane. In the split projected $B$
channel the two offset slots supply all affine functions
together with the products of $z$ by linear forms. Including
the partner gives all homogeneous quadratics vanishing on
$\{z=w=0\}$. The dimension after evaluation is eleven, because
only one independent combination of the two radial identities
belongs to these formal directions. One nonreceiving square
adds a nonradial restriction and the $A$ mixed block adds
three, giving 15. These counts use only within-orbit input
and output directions, so their full off-diagonal projections
vanish. The number of projected cross-null ranks is at least
$14+14+15=43$.

#### Rank supported on the intersection plane

Output derivatives give two copies of $D$ on $I$, of combined
dimension 18. Let $\mathcal T_A$ be the scalar sector with zero
$B$ mixed and off-diagonal projections. The intersection
$D_A=D\cap\mathcal T_A$ has dimension six, since the $B$
diagonal mixed projection has rank three. In the outside-line
case it is
\[
 D_A=\operatorname{span}\{1,u,P^2,Q^2,u^2,v^2\}.
\]
Indeed $1,u\in D$ permit removal of the offset terms, and the
pure mixed-null relation of the four homogeneous $A$ pair
forms recovers $z$ from their squares. In the proportional
case it is instead
\[
 D_A=\operatorname{span}\{1,u,P^2,Q^2,u^2,z\}.
\]
The doubled function $z$ and the constant have already been
recovered in the pure part of $D$.

Each unsupported $A$ unit gives at least three more directions
through its five affine inputs in the same orbit. These counts
add because their actual readouts form a basis of $I$.
For a form $u+d_i$ with $d_i\ne0$, comparison of linear parts
in $(u+d_i)g\in D_A$ forces the homogeneous part of the affine
multiplier $g$ to be proportional to $u$. The kernel has
dimension at most two.

In the outside-line case the homogeneous form $v$ has a
multiplier with zero constant term whenever $vg\in D_A$,
because $v$ is independent of $u$ and $u$ is the only linear
direction in $D_A$. In the homogeneous quadratic comparison
the available span has dimension at most six, generated by
the four squares and the two radial forms. At least four
independent restrictions survive on $v=0$. In the reflected
$u,v$ axes the restrictions of $u^2$ and the two radial
forms are independent, since $u^2$ has a mixed coefficient
and the radials are still independent. The square $P^2$ gives
a fourth independent restriction: on $u=v=0$ it is nonradial,
and the other three are radial or zero there. Multiplication
by $v$ is injective on homogeneous linear forms, so at most
two independent multipliers can have their product in the
available span.

If one unsupported slot is homogeneous in the proportional
case, the corresponding multiplier may have a constant
term. Its homogeneous part must be proportional to $u$.
For this, restrict its quadratic product to $u=0$. The
available homogeneous square and radial terms are
$P^2,Q^2,u^2,z,\|x\|^2,\|y\|^2$. The five terms other than
$u^2$ have independent restrictions. This is exactly the
restriction calculation on the third form's zero hyperplane
in the [three-unit line proof](THREE-UNIT-FOURIER-COUPLING.md#directions-supported-on-i-in-the-cross-null-kernel):
in the effective triple $P,Q,u$, mixed trace cancellation
gives the homogeneous quadratic combination proportional to
$-t(P^2-Q^2)/(2r)+u^2$, and removing its mixed and radial
parts gives the doubled function $z$. The principal-axis
exclusion and nonzero ratios required by that calculation
hold here. The product kernel therefore again has dimension
at most two. This proves at least six supported ranks beyond
the two copies of $D$.

In the proportional configuration there are two more supported
directions from the $B$ split slots and partner. Take the two
input syzygies that project to zero in the receiving channel
by varying one split slot by $w$ and the partner by
$-(z+a)$ or $-(z+b)$, scaled by their projected readouts.
The respective readout differences are $2K+\beta_1 e$ and
$2K+\beta_2 e$, which are independent. Their $B$ mixed-skew
projections are nonzero. This gives two ranks beyond the
square directions and the six $A$ input directions, all of
which have zero skew projection in the $B$ block.

The outside-line case thus has rank at least $36+43+18+6=103$.
The proportional case has rank at least $34+43+18+6+2=103$.
These are successive counts by the full off-diagonal projection,
then the quotient output in its kernel, then the supported
directions. They do not require a transversality assertion.
The remaining split-block cases are treated next.

### Completing the split five-unit block with injective mixed quotient

Keep the assumption of the preceding section that $E_B$ projects
injectively modulo $I$ and that the projected five-unit block
has a split pair with both duplicate readouts nonzero in the
quotient. Keep the independent vectors $e,K$ in $I$, with $A$
doubles along $e$ and $A$ fundamentals along $K$. The following
cases complete the bound $\operatorname{rank}J\ge103$ for this
$B$ configuration. The possible $A$ quotient supports are two,
three and four since the quotient harmonic form has rank two.

#### The remaining support-two geometry

Assume $e\in E_A$ and the two unsupported $A$ harmonic forms
are not proportional. Their readouts are independent in $I$.
The rank-one fundamental output along $K$ forces exactly one
of their offsets to be nonzero. The readout of that unit is
on $\mathbb R K$. Call that form $l+d$, and the other $u$.
The supported pair is the homogeneous $P,Q$ as before.

We show that $l$ duplicates one of the supported harmonic
forms and that $u$ is bilateral, nonprincipal and has readout
on $\mathbb R e$. Take a scalar functional annihilating
$E_A$ in $U_A$. Let its supported weights be $a_0,b_0$ and its
unsupported weights be $k,w$, with $k\ne0$ because $K$ is
independent of $e$. Its mixed block and doubled terms vanish.
With just one bilateral unsupported unit, its axis must be
nonprincipal to give mixed rank three. Its weight would then
vanish by the off-principal mixed equation. The remaining
mixed equation forces $a_0=b_0=0$, leaving only the nonzero
one-sided doubled term of the offset unit. Thus both unsupported
units are bilateral.

Normalize their left lengths and write their ratios as
$t_l,t_u$, and their first-axis doubled codes as $Q_l,Q_u$.
Write $Q_0$ for the principal first-axis code of the supported
pair. Suppose both unsupported codes lie outside
$\mathbb R Q_0$. Comparison of the off-principal coordinates
of the left doubled equation and the trace-free mixed equation
forces $w\ne0$ and $t_l=t_u=t$. The left, right and mixed
equations now give
\[
 (r^2-t^2)(a_0-b_0)=0,\qquad
 r(a_0+b_0)=t(a_0-b_0),\qquad
 r(a_0-b_0)+t(k+w)=0 .
\]
If $t^2\ne r^2$, the first two give $a_0=b_0=0$ and the
last gives $w=-k$. The left doubled equation then forces
$Q_l=Q_u$, so the two harmonic forms are proportional.
If $t=r$, the second equation gives $b_0=0$ and the
mixed equation is a relation among the rank-one projectors
of the first principal direction and the two unsupported
directions. Three distinct projective directions in a real
plane give independent rank-one symmetric projectors.
This follows by testing with the product of linear forms
vanishing on two of the lines, which is nonzero on the third.
Thus the unsupported axes would have to coincide, again making
the forms proportional. If $t=-r$, the same argument uses
$a_0=0$ and the second principal direction. These contradictions
show that at least one unsupported code is principal.
If only $Q_u$ were principal, the left doubled equation in the
off-principal coordinate would contradict $k\ne0$. Both cannot
be principal by mixed rank three. Hence $Q_l=\epsilon Q_0$
with $\epsilon=\pm1$, $Q_u$ is nonprincipal, and the same
equation gives $w=0$. Now
\[
 a_0-b_0=-k\epsilon,\qquad
 r(a_0-b_0)+kt_l=0
\]
by the left doubled and mixed trace equations. Thus
$t_l=r\epsilon$, so $l$ duplicates the corresponding
supported slot. Relabel it $P$. Since $w=0$ and the other
unsupported column is in $I$, that readout lies on
$E_A\cap I=\mathbb R e$.

The actual $A$ forms are therefore $P,Q,P+d,u$, with the
unsupported readouts on $K,e$ respectively. The $A$
intersection of the side tensor span with output in $I$
is generated by $K\otimes P_{\rm side}$ and
$e\otimes u_{\rm side}$. Each off-diagonal intersection with
the $B$ tensor span is one-dimensional, giving full cross
rank $34$. The pure square span is $\operatorname{span}\{1,P,z\}$
by the same mixed-null calculation as in the preceding section.
Here the $A$ mixed-null direction is the difference of
the two squares with harmonic part $P$. The $B$ mixed-null
doubled part is along $P$ because the nonzero $A$ fundamental
function is $P$. This gives
\[
 D_A=\operatorname{span}\{1,P,P^2,Q^2,u^2,z\}.
\]

Modulo $I$ in the full cross-null kernel, the $A$ scalar
channel has 13 ranks from its nine pair and constant directions,
the nonradial restriction of $u^2$ on $P=Q=0$, and three
$B$ mixed ranks. The other unsupported square restricts to
a constant there. The two $B$ channels still give 29,
for a total of 42. Output derivatives give 18 supported ranks.
The $P+d$ input supplies at least three more by linear
comparison. The $u$ input supplies four. Indeed the only
linear direction in $D_A$ is $P$, so the constant multiplier
of $u$ must vanish. For the homogeneous comparison, the
effective triple $P,Q,u$ satisfies the same mixed trace and
doubled equations as in the three-unit line proof: the
merged $P$ readout and the $Q$ readout differ by a nonzero
multiple of $e$, canceling the trace of $u$ with its readout
on $e$. Thus $P^2,Q^2,z$ and the two radial forms have independent
restrictions on $u=0$. Only a homogeneous multiplier
proportional to $u$ can remain in the kernel. The two $B$
split-partner skew directions add two more beyond the $A$
inputs and the square span. The result is rank at least
$34+42+18+7+2=103$.

#### Support three

If $e$ were outside $E_A$, the clean four-unit lemma modulo
$e$ would pair the four projected readouts. The scalar
quotient functional would then have even support since it
is nonzero on both or neither member of each pair. Hence
$e\in E_A$. By the scalar quotient geometry above, the
three supported harmonic rows lie in the two eigendirections
of the reflection, with exactly one direction repeated.
Normalize them to $P,P,Q$ with ratios $r,r,-r$, and call
the fourth form's homogeneous part $u$. The fourth column
is bilateral and its axis is nonprincipal to give mixed
rank three. Its readout lies on $E_A\cap I=\mathbb R e$,
as it alone supplies the nonprincipal symmetric mixed
coordinate. The three harmonic forms $P,Q,u$ are independent:
the span of the first two is the graph of the scaled
reflection and the third has collinear sides in the common
right-rotated coordinates, outside the reflection's axes.

The quotient fundamental equation now forces the singleton
supported offset on $Q$ to vanish and the two offsets $a,b$
on $P$ to have zero weighted sum in the scalar quotient.
The offset on $u$ vanishes as well. Its fundamental output
would be on $e$ and cannot be canceled by the $P$ fundamental
in the independent harmonic direction, whereas all $A$
fundamentals lie on $K$. At least one duplicated offset is
nonzero because $A$ has a nonzero fundamental. Its quotient
weights are both nonzero, so both offsets are nonzero,
and they are distinct by square independence.

Let the duplicate readouts be $\widetilde C_1,\widetilde C_2$.
The merged readout and the readout of $Q$ can be written
$R+\ell e,R-\ell e$, with $\ell\ne0$ by the mixed trace equation
including $u$. Write the duplicate quotient coefficients as
$\widetilde c_1,\widetilde c_2$. Their sum is one, and
$a\widetilde c_1+b\widetilde c_2=0$. The effective $A$
fundamental along $P$ is nonzero on $K$, so
$\widetilde C_1/\widetilde c_1-\widetilde C_2/\widetilde c_2$
is a nonzero multiple of $K$. Thus their normalized readouts
are $R+\ell e+\gamma_i K$ with $\gamma_1\ne\gamma_2$.
This gives the same $A$ simple tensor kernel, generated by
$K\otimes P_{\rm side}$ and $e\otimes u_{\rm side}$, as
in the preceding case and again full cross rank 34.

The pure square span and $D_A$ are unchanged from the
remaining support-two case, using the square difference
of $P+a,P+b$. The split scalar $A$ channel has eleven same-orbit
directions from all affine forms and the homogeneous quadratics
vanishing on $P=Q=0$, one from the nonradial restriction of
$u^2$, and three from the $B$ mixed block. Together with 29
projected $B$ ranks this gives 44. The $u$ input gives four
supported ranks beyond the 18 square directions by the same
effective-triple restriction. A split-slot and $Q$ input
syzygy gives an additional $A$ skew direction with a nonzero
$K$ component: the readout differences are
$2\ell e+\gamma_i K$ and at least one $\gamma_i\ne0$.
It is independent of the $u$ directions on $e$.
The two $B$ skew directions add independently. Therefore
the rank is at least $34+44+18+4+1+2=103$.

#### Support four is impossible

If $e$ were outside $E_A$, the clean four-unit lemma modulo
$e$ would make the $A$ harmonic row matrix invertible.
The full-support scalar quotient harmonic form would then
have rank four by congruence, contradicting its established
rank two. Hence $e\in E_A$. The full-support scalar quotient
geometry then gives $\operatorname{rank}Z_A=3$, where $Z_A$
is the matrix of the four harmonic rows.

Consider all scalar functionals on $U_A$ that annihilate $e$.
Their doubled terms vanish, and their mixed slices range along
one nonzero line. Their clean determinants vanish since
$\operatorname{rank}Z_A=3$. Therefore the two radial linear
forms satisfy $\alpha\beta=u_0^2$, after normalizing the
single mixed coordinate $u_0$. Factorization of this
identity gives $\alpha,\beta$ proportional to $u_0$.
A nonzero scalar functional annihilating $E_A$ thus has
zero harmonic quadratic matrix. Its weight vector has support
of size at most two. Indeed the three-dimensional column
span of $Z_A$ is totally isotropic for a diagonal form on
$\mathbb R^4$ with those weights, and support size $s$ permits
isotropic dimension at most $4-s+\lfloor s/2\rfloor$.
Support one would force a constant unit, so exactly two
rows are proportional.

Normalize these rows to the same harmonic form. The merged
three harmonic rows are independent. In the full-support
scalar quotient, the unmerged two weights are nonzero, so
rank two forces the merged weight to vanish. The quotient
fundamental equation along the independent merged row forces
the weighted sum of the duplicated offsets to vanish too.
Since the two nonzero scalar weights sum to zero, the two
normalized offsets coincide, contradicting square independence.

This completes the rank-103 bound for the $(3,4)$ output-span
case with split projected $B$ block and injective projection of
its mixed target plane.

## A zero projected readout in the injective five-unit block

Continue with output dimensions \((3,4)\) and injective projection
of \(E_B\) modulo \(I\). The \(B\) projected harmonic rank is four.
If all five projected readouts are nonzero, its projected fundamental
equations put all offset-bearing readouts on one line. There are two
or three such rows. At least one offset is needed to cancel the
nonzero \(A\) doubled output, one term cannot cancel in the quotient,
and four offset-bearing rows would leave at most one mixed term in
a scalar channel annihilating their line. Three are excluded by the
[paired obstruction](THREE-UNIT-FOURIER-COUPLING.md#a-paired-obstruction-when-the-mixed-span-has-dimension-three),
since the \(B\) mixed rank is three and the three offset rows have
harmonic rank at most two. Two give the split-pair branch above.

Suppose instead that a projected readout is zero. There is only
one, since the clean quotient with its full mixed plane requires
four harmonic rows. The four other units are two clean homogeneous
pairs. The remaining form is \(p+b\) with readout on a line
\(\mathbb R e\subset I\), and \(b\ne0\) since its fundamental
cancels the nonzero \(A\) doubled output. Thus \(\mathbb R e\)
is the \(A\) doubled-output line. Write \(K\) for a second
direction in \(I\), and use \(f_B\) for the scalar doubled
function of the clean \(B\) four-unit mixed-null relation.

In each of the two \(B\) pairs the readout difference has nonzero
\(K\) component. Indeed the \(K\) components on the clean four
forms are mixed-null, since the extra readout lies on \(e\).
They are nonzero because the full \(B\) readout span has
dimension four. The one-dimensional mixed-null relation on the
clean shapes has opposite nonzero coefficients within both
pairs. The corresponding doubled term \(f_B\) is nonzero,
since the two left doubled axes are independent. Exactness
therefore gives a nonzero \(A\) fundamental on \(K\) proportional
to \(f_B\).

### Rank directions common to these cases

All the shapes counted below are bilateral. For \(A\) this will
follow from its normalized paired shapes or the effective triple
in each case. On \(B\) the clean four shapes are bilateral by
the clean pair equations, and \(p\) is bilateral because the
\(A\) doubled output on \(e\) has nonzero components on both
input sides, as shown below.

On either side the \(B\) simple tensor span has dimension five,
its projection along \(I\) has dimension four, and the kernel
is the line spanned by \(e\otimes p_{\rm side}\). The two clean
projected \(B\) channels give at least 27 ranks in the full
off-diagonal kernel. In each channel the pair and available
constant give nine ranks, the other pair adds one square with
a nonradial restriction, and the \(A\) diagonal mixed block
adds three. The extra square adds a linear restriction in a
channel whenever \(p\) is outside its mean plane, since \(b\ne0\).
The two mean planes are graphs of nonproportional scaled
reflections, and have zero intersection, so at least one of
these linear restrictions survives. The constant function is
in the scalar square span since a functional killing
\(E_A+E_B\) gives a nonzero target constant.

The \(I\) copies of the square span give 18 ranks. There are
also two independent \(B\) mixed-skew directions supported on
\(I\). The \(p+b\) input variation gives a skew direction on
\(e\). Rotating a clean pair by varying its two forms \(m,n\)
in directions \(n,-m\) gives its product \(mn\) times the
readout difference, which has nonzero \(K\) component. Its
mixed skew is nonzero. These directions are detected separately
from the square copies and the \(A\) input variations.

We use the two pure radial directions from the same two clean
\(B\) pairs in the cases with \(e\in E_A\). For a normalized
reflection pair, take the radial variations in both slots
and remove their constant using square copies. Their remaining
pure \(A\) function in the readout difference has doubled
codes \((Q_i,-s_i^2Q_i)\), where \(Q_i\) is its first-axis
code and \(s_i\ne0\) is its signed ratio. The two scalar
radial functions are independent modulo \(f_B\). Indeed the
left codes of the two pairs are independent, so coefficients
of a putative combination giving \(f_B\) would be determined
on the left. On the right the radial codes have the opposite
sign from the corresponding right code of \(f_B\). Since the
readout differences have nonzero \(K\) components, these give
two ranks whenever the prior supported pure \(A\) directions
have \(K\) components only on \(f_B\).

### The doubled line outside \(E_A\)

Take \(K\) on \(E_A\cap I\). In this case \(e\) has nonzero
constant projection, because \(E_A+E_B+\mathbb R e\) spans the
full output. Projecting \(A\) along \(e\) gives two clean
homogeneous shapes per pair, since its full mixed plane is
preserved and the doubles vanish. Their harmonic matrix is
invertible. The singular scalar quotient along \(I\) thus
has support two. Its pair \(P,Q\) has zero offsets, and the
other pair has forms \(u+d_u,v+d_v\). The two unsupported
readouts coincide on a nonzero \(K\) component and are
independent in \(I\). Their \(e\) weight difference is nonzero
by the \(A\) mixed-null relation. The left and right doubled
codes of \(A\) on \(e\) are nonzero: each consists of two
independent pair codes with nonzero weights, with nonzero
squared amplitude ratios on the right.

The \(A\) kernel of the side-tensor projection along \(I\)
is spanned by the two unsupported side tensors. It has
no nonzero tensor supported on \(e\) alone, because the
two side vectors are independent and both readouts have
nonzero \(K\) component. Hence neither off-diagonal block
has an intersection between its \(A\) and \(B\) contributions,
and the full off-diagonal rank is 36.

In the cross-null kernel the projected \(A\) channel gives 14:
nine from its pair and constant, three from the \(B\) mixed
block, and two independent restrictions of the unsupported
squares. If both \(d_u,d_v\ne0\), those restrictions have
independent linear parts on \(P=Q=0\). If exactly one
vanishes, its square has a nonradial quadratic restriction
and the other square has a nonzero linear restriction.
At least one offset is nonzero because the \(K\) fundamental
is nonzero.

Let \(D_A\) be the intersection of the scalar square span
with the sector having zero \(B\) mixed projection. It has
dimension six. In this case it is generated by
\(1,f_B,P^2,Q^2,(u+d_u)^2,(v+d_v)^2\).
The four \(A\) squares and the two displayed pure functions
belong to the sector. These six functions are independent:
the only \(A\) mixed-null combination of the four \(A\)
squares has nonzero \(A\) doubled part on \(e\), while \(f_B\)
is a pure \(A\) fundamental and \(1\) is constant. Exactness
gives \(f_B\in\operatorname{span}\{u,v\}\), more precisely a
nonzero multiple of \(d_u u+d_v v\).

Each unsupported \(A\) unit adds at least three ranks from
its five affine input variations modulo \(D_A\), independently
because their readouts form a basis of \(I\). For a nonzero
offset at \(u\), linear parts force the homogeneous multiplier
into \(\operatorname{span}\{u,v\}\). Its \(v\) coefficient
then vanishes because \(uv\) has nonzero \(A\) mixed skew
and the comparison squares have none. The kernel has
dimension at most two. With a homogeneous form \(v\), the
only pure linear direction of \(D_A\) is \(u\), so the
constant part of the multiplier must vanish. At least four
independent restrictions survive on \(v=0\) among the four
comparison squares and the two radial forms. The restrictions
of \(u^2\) and the two radial forms are independent in the
reflected \(u,v\) axes. A principal square adds a nonradial
restriction on the further zero plane \(u=v=0\). The
homogeneous comparison thus allows at most two distinct
multipliers. The total bound is
\[
36+14+27+18+6+2=103.
\]

### The doubled line in \(E_A\)

Now \(E_A\cap I=\mathbb R e\). Support four in the scalar
\(A\) quotient is impossible by the support-four exclusion
above. Its proof uses the doubled-output line and the clean
quotient geometry, which are the same here. We treat the
remaining support-two and support-three possibilities.

The effective \(A\) homogeneous shapes in all three cases
below are \(P,Q,h\), with the repeated shape merged and
\(h\) nonprincipal with effective readout on \(e\).
Their signed ratios are \(r,-r,t\), all nonzero. The mixed
trace relation makes the difference between the effective
\(P,Q\) readouts proportional to \(e\) with coefficient
\(-t/r\) relative to the effective \(h\) readout. Therefore
the pure doubled function on \(e\) is the pure part of
\(h^2-t(P^2-Q^2)/(2r)\), after removing the mixed and radial
parts. Both its left and right doubled codes are nonzero
by independence of the principal and nonprincipal codes.
Write \(z\) for the nonzero \(B\) fundamental proportional
to this function on the grid. This proves the claimed
bilaterality of \(p\) and supplies the same six-restriction
calculation as for a three-unit triple.

**Three supported weights.** The quotient geometry gives
supported harmonic rows \(P,P,Q\), and one unsupported
nonprincipal row \(h\) whose readout lies on \(e\).
The quotient fundamental equation forces the offset of
\(Q\) to vanish and the weighted sum of the two principal
offsets in that quotient to be zero. The \(A\) fundamental
on \(K\) is nonzero and comes exclusively from the repeated
principal rows. Thus their actual offsets are both nonzero
and distinct. Write the forms as \(P+a,P+b,Q,h+d\), allowing
an arbitrary offset \(d\) on the \(e\) row. The \(K\)
fundamental also gives \(f_B\parallel P\).

The normalized readout difference of the repeated slots
has nonzero \(K\) component. On either input side the \(A\)
kernel of projection along \(I\) is spanned by that
difference tensored with the principal side vector, and
by \(e\otimes h_{\rm side}\). Its intersection on the
output line \(e\) is one-dimensional. Thus each off-diagonal
block loses one rank to intersection and the total rank is
34. In the projected \(A\) channel the split pair gives
eleven same-orbit ranks, the nonprincipal square adds one,
and the \(B\) mixed block adds three, for 15.

Here
\[
D_A=\operatorname{span}\{1,P,P^2,Q^2,(h+d)^2,
                               z+\alpha P+\beta h\}.
\]
The duplicate difference gives \(P\) modulo constants.
The five \(B\) squares have a two-dimensional mixed kernel,
with functions \(f_B\parallel P\) and a combination including
the extra square and hence the \(z\) term. The remaining
pure linear terms of that combination follow from cancellation
with the \(A\) fundamentals. These six generators exhaust
\(D_A\). The six-restriction calculation on \(h=0\) forces
the homogeneous part of an affine kernel multiplier of
\(h+d\) to be proportional to \(h\). Its constant part
adds no kernel dimension since \(h\notin D_A\). This gives
four more supported ranks on \(e\). A split slot and the
\(Q\) input give a supported \(A\)-skew direction with
nonzero \(K\) component by the usual projected input
syzygy; at least one slot gives that component since their
normalized readout difference has one.

The two supported \(B\) skew directions and this \(A\)
skew direction cannot occur in a combination with pure
\(A\)-fundamental output, because the earlier inputs on
\(e\) have no \(A\) skew on \(K\), and no earlier directions
have \(B\) skew. Thus the prior pure \(A\) directions have
\(K\) component only on \(P\). Both \(B\) radial directions
add independent ranks modulo that function. The total is
\[
34+15+27+18+4+1+2+2=103.
\]

**Two supported weights and proportional unsupported forms.**
Normalize the forms as \(P,Q,h+a,h+b\), with \(a\ne b\)
by square independence. The two unsupported readouts form
a basis of \(I\), and their sum lies on \(e\) because their
shared nonprincipal harmonic shape alone gives the
off-principal mixed coordinate. Their fundamental implies
\(f_B\parallel h\). The \(A\) side kernel is
\(I\otimes\mathbb R h_{\rm side}\), so the off-diagonal
rank is 34. In the scalar \(A\) quotient the pair gives
nine ranks, the two unsupported squares give a nonradial
quadratic and a nonzero linear restriction on \(P=Q=0\),
and the \(B\) mixed block gives three. This gives 14.

Now \(D_A=\operatorname{span}\{1,h,P^2,Q^2,h^2,z\}\).
The six-restriction calculation gives at most two kernel
dimensions for each affine variation space of \(h+a\) or
\(h+b\): the homogeneous multiplier must be proportional
to \(h\), and the constant multiplier is one-dimensional.
Their independent readouts give six ranks. The same
homogeneous comparison implies that their pure
\(A\)-fundamental residues are on \(h\) in each channel.
The two \(B\) radial directions therefore add independent
ranks through their \(K\) components modulo \(h\).
The total is
\[
34+14+27+18+6+2+2=103.
\]

**Two supported weights and nonproportional unsupported forms.**
The forms are \(P,Q,P+d,h+b\), with \(d\ne0\), the duplicate
readout independent of \(e\), and the nonprincipal readout
on \(e\). For this classification, use the scalar mixed and
doubled equations in the earlier [support-two
geometry](#the-remaining-support-two-geometry). Their argument
uses the nonzero projection to \(K\) of one offset-bearing
unsupported readout, which follows here from the nonzero
\(K\) fundamental. It first excludes a one-sided unsupported
row and then forces that offset-bearing form to duplicate
a principal slot. The other unsupported readout has zero
\(K\) weight and so lies on \(e\). Its offset \(b\) is
arbitrary in the current argument.

The two unsupported side tensors give an \(A\) kernel whose
intersection on \(e\) is the line \(e\otimes h_{\rm side}\).
The off-diagonal rank is 34. The \(A\) quotient has 13 ranks,
from its nine pair and constant directions, one nonradial
restriction from the \(h+b\) square, and three \(B\) mixed
directions. The scalar \(D_A\) is
\(\operatorname{span}\{1,P,P^2,Q^2,(h+b)^2,z+\alpha P+\beta h\}\),
by the same mixed-kernel decomposition as for support three.
In particular \(f_B\parallel P\). The \(h+b\) input adds
four supported ranks on \(e\).

For \(P+d\) we need the stronger pure-direction statement
that its affine variations modulo \(D_A\) can leave a pure
\(A\) fundamental only on \(P\). Restrict the homogeneous
comparison forms to \(P=0\), taking
\(x=x_2,\ y=y_1,\ v=y_2\) and \(x_1=-ry\).
In these coordinates the five relevant forms are
\[
\begin{split}
Q^2&=(x-rv)^2,\qquad U=x^2+r^2y^2,\qquad V=y^2+v^2,\\
h^2&=\big[c(t-r)y+s(x+tv)\big]^2,\\
M_0&=Sxy-rSyv-rCy^2-Cxv,\qquad
C=c^2-s^2,\quad S=2cs .
\end{split}
\]
The restricted \(z\) can be replaced by \(M_0\) modulo the
other forms. Indeed \(M_0\) is the restriction of
\(x^\top Q_n y\) in the homogeneous doubled calculation,
with nonzero coefficient \(t\). For columns
\((Q^2,U,V,h^2,M_0)\), the coefficient minor with monomial
rows \((x^2,v^2,xv,xy,yv)\) is
\(8c^2rs^2(t-r)(t+r)\). At \(t=r\) and \(t=-r\), instead
use rows \((x^2,y^2,v^2,xv,xy)\). The two minors are
\(16cr^3s^3\) and \(-16c^3r^3s\), respectively. Thus rank
five holds throughout since \(c,s,r\ne0\).

It follows that the homogeneous comparison span including
\(P^2\) has restriction kernel exactly \(\mathbb RP^2\).
Because multiplication by \(P\) is injective, a homogeneous
multiplier \(\ell\) with \(P\ell\) in that span is proportional
to \(P\). Its square representative is proportional to
the homogeneous square \(P^2\), so the corresponding linear
residue of \((P+d)\ell\) is on \(P\). Including the
constant multiplier gives at most two kernel dimensions
and at least three new supported ranks. It follows as
well that the prior pure \(A\) directions have \(K\)
component only on \(P\). Both \(B\) radial directions
add ranks modulo this function. The total is
\[
34+13+27+18+4+3+2+2=103.
\]

This proves the lower bound for every injective projected
mixed-plane configuration in dimensions \((3,4)\).

## Noninjective projection of the five-unit mixed plane

In dimensions \((3,4)\), suppose that \(E_B\) does not project
injectively along \(I\). Write \(L_A=E_A\cap I\),
\(L_B=E_B\cap I\). Both are lines and \(I=L_A\oplus L_B\).
Then \(U_A=E_A\oplus L_B\) has no constant projection. The
two-dimensional \(B\) quotient has one mixed target line \(S\)
and an independent constant direction. A functional \(f_0\)
annihilating \(S\) has nonzero target constant. The clean
scalar quadratic determinant is \((\alpha\beta-u^2)^2\), where
\(u\) is the single mixed coordinate.

The harmonic rank of \(B\) is at least three. Rank two would
make the right vectors a fixed linear function of the left
vectors, since the mixed target uses both planes. In the
common right-rotated coordinates the three distinct bilateral
directions required for mixed rank three would then be
eigenlines, making that function scalar. The right doubled
output would have rank two in \(E_B\), whereas it lies in \(I\)
and \(E_B\cap I\) is a line.

### Positive-rank constant quadratic forms

For rank two, exchange input sides so the left radial term is
nonzero and the right term zero. On the support of \(f_0\), of
size \(m\), the left column span is a definite two-plane. The
right column span is totally isotropic in its nondegenerate
orthogonal complement, so its rank is at most
\(\lfloor(m-2)/2\rfloor\). Support three leaves at most two
bilateral shapes. Support four makes the supported right rank
at most one. Common right rotation then makes all supported
bilateral mixed matrices proportional, so the omitted row
cannot raise mixed rank to three. Support five leaves right
rank at most one globally. Thus support is exactly two.

The supported units are an orthogonal left-only pair with
zero offsets by the scalar fundamental equation. The other
three give independent mixed rank-one matrices, so their full
readouts lie in \(E_B\). Their harmonic rank is three, by the
same rank-two right-double argument as above. The projected
fundamental equation forces their offsets onto readouts in
\(L_B\). At least one offset is nonzero because \(A\) has
nonzero doubles. Thus \(A\) doubles along \(L_B\), and
projecting \(A\) along \(L_B\) gives two clean pairs with full
mixed plane. Its singular quotient along \(I\) has support two.
The unsupported pair has independent right vectors and a
common nonzero \(L_A\) readout component, so a nonzero
\(A\) fundamental on \(L_A\) cannot be one-sided.
However \(B\) doubles on \(L_A\) come solely from the two
left-only rows. Their normalized \(f_0\) weights coincide and
their readout difference has nonzero \(L_A\) component, since
the other three readouts span \(E_B\) and \(U_B\) has dimension
four. This contradicts the fundamental cancellation.

For rank four the support is four or five. At support five
all readouts project nontrivially. The one-dimensional
harmonic relation kernel places the offset-bearing readouts
on one line \(Q\) with nonzero \(f_0\) component. There are
two or three offset-bearing rows: one cannot cancel, and
annihilating \(Q\) retains a nonzero mixed scalar slice and
requires at least two remaining rows.

- With two offsets their harmonic rows are proportional.
  Merging them leaves four shapes of harmonic rank four.
  The even-inertia argument of the clean four-unit lemma
  gives two projected pairs. Each must have nonzero mixed
  term, since a homogeneous pair realizing a pure constant
  is one-sided and would leave at most two distinct mixed
  matrices. The pairs have their mixed slices on the same
  line. Hence in common right-rotated coordinates their
  reflected pairs use the same two axes. This gives mixed
  rank at most two even before projection.
- With three offsets their harmonic span is two-dimensional.
  In adapted coordinates the scalar determinant is a
  nonzero constant times the square of their common weight
  times the two remaining weights. Since it is a square,
  the last two readouts lie on another common line \(T\).
  If the \(T\) channel were pure constant, its two units
  would be one-sided. The three offset rows would then
  give independent mixed rank-one matrices and have full
  readouts in \(E_B\), contradicting their \(f_0\) weights.
  If the \(Q\) channel were pure constant, its harmonic
  rank would be two by generic total rank four. The
  definite two-plane on one side forces the other to
  vanish in the nondegenerate one-dimensional complement,
  leaving only two mixed terms. Thus the \(Q\) channel
  is mixed, so the three offset rows are on a scaled
  reflection mean plane. The all-nonzero offset relation
  makes their left directions distinct. Common right
  rotation would make them three eigenlines of the reflection,
  which is impossible.

At support four the supported offsets vanish by harmonic
independence. The omitted unit \(p+b\) has nonzero offset
and zero projected readout. The four clean shapes pair into
two projected lines by even inertia. If either pair were
pure constant it would be one-sided, and the other pair
and \(p\) would give the three independent mixed matrices.
Their full readouts would lie in \(E_B\), contrary to the
other pair's nonzero \(f_0\) weights. Thus both pairs have
the same projective axes in common rotated coordinates,
with distinct ratios by harmonic rank four. Only \(p\)
has off-principal mixed part, so its readout lies on
\(E_B\cap I=L_B\). It is bilateral and nonprincipal.

The \(A\) doubled line is \(e=L_B\), so \(A\) projected
along \(e\) has two clean pairs. Its unsupported pair
\(u+d_u,v+d_v\) has a common nonzero \(L_A\) readout
component. The \(B\) doubled output on \(e\) cannot vanish:
the off-principal double from \(p\) cannot be canceled
by the four principal shapes. Thus some \(A\) offset is
nonzero, making its \(L_A\) fundamental nonzero by
independence of the unsupported harmonic pair. Some clean
\(B\) pair therefore has nonzero \(L_A\) weight difference.

The outside-line zero-column count above applies to these
shapes. Neither \(A\) side kernel has an \(e\)-only tensor,
and the \(B\) kernel is \(e\otimes p_{\rm side}\), giving
off-diagonal rank 36. Neither \(B\) pair mean plane contains
the off-principal \(p\), so both give 14 projected ranks,
as does \(A\). The scalar square intersection with zero
\(B\) mixed part is generated by
\(1,f_B,P^2,Q^2,(u+d_u)^2,(v+d_v)^2\), where \(f_B\)
is the nonzero \(L_A\) doubled function. Its independence
follows from the nonzero \(A\) mixed-null doubled part,
the nonzero pure \(A\) fundamental \(f_B\), and the
constant. The unsupported-input comparison gives six
ranks. The extra input at \(p\) and a clean pair spin
give independent \(B\) skew directions on \(e\) and with
nonzero \(L_A\) component. Thus the rank is at least
\(36+42+18+6+2=104\).

### Offset-only constant and the effective \(B\) triple

Suppose now that both \(f_0\) radial terms vanish. On its
support of size \(m\), the harmonic image is totally
isotropic in the nondegenerate orthogonal complement of
the offset vector, which has nonzero weighted norm.
Thus its rank is at most \(\lfloor(m-1)/2\rfloor\).
Full harmonic rank four would require supported rank at
least \(m-1\), impossible for nonconstant supported
rows. The full rank is therefore three. The supported
rank is now at least \(m-2\) and at least one, forcing
support exactly three and supported rank one.

Normalize the three supported forms to \(z+a_i\), with
readouts \(V_i\). Their offsets are distinct: the zeroth
and first \(f_0\) moments vanish and the second does
not. Their squares span \(1,z,z^2\). Put
\(R_j=\sum_i a_i^jV_i\) for \(j=0,1,2\).
The three effective homogeneous shapes after merging
have independent mixed matrices and full readouts in
\(E_B\). Their harmonic rows are independent. The clean
nonzero mixed scalar quadratic has rank two, so exactly
two effective quotient weights are nonzero. They form
a principal pair and the third effective readout lies
on \(L_B\). Denote their forms by \(P_B,Q_B,h_B\).
They are bilateral and the third is nonprincipal.
The \(B\) doubled output is nonzero on \(L_B\), by the
effective triple calculation and exactness, so the
\(A\) fundamental also lies on \(L_B\).

The projected fundamental equations place \(R_1\) in
\(I\). The moment \(R_2\) has nonzero constant component,
and the Vandermonde matrix recovers the three repeated
readouts from \(R_0,R_1,R_2\). Since \(U_B\) is spanned
by \(E_B,R_1,R_2\) and has dimension four, \(R_1=e_0\)
has nonzero \(L_A\) component. If \(z\) is principal,
take \(z=P_B,w=Q_B\); the partner offset vanishes, and
the standalone third can have an offset \(\delta\).
If \(z=h_B\), both remaining offsets vanish. Thus the
\(A\) doubled rank is two exactly when \(B\) repeats
a principal and the standalone third offset is nonzero.
Otherwise its doubled line is \(\mathbb R e_0\).

#### The \(A\) configurations

Support four in the \(A\) scalar quotient is impossible
in this branch. It forces harmonic rank three, and
\((\nu_jd_j)_j\) spans the kernel of \(Z_A^\top\). All
offset-bearing readouts project to one line modulo
\(L_B\), because the \(A\) fundamental lies on \(L_B\).
If at least three offsets were nonzero, their readouts
would be dependent. With all rows bilateral the trace
relation has support four, excluding a dependent triple.
With a one-sided row only the three bilateral readouts
could be dependent, and they lie in \(E_A\) and span it
by independence of their mixed matrices. They cannot
project to a line modulo \(L_B\). Thus there are exactly
two offset rows. They are proportional, and merging
them gives three independent harmonic forms. The merged
weight must be zero by full-support scalar rank two,
and the merged offset-weighted sum must also vanish.
This forces identical normalized offsets, contradicting
square independence.

The remaining configurations use the normalized principal
pair \(P,Q\) of \(A\).

- At support three the forms are \(P+a,P+b,Q,h\), where
  the nonprincipal \(h\) readout is on \(L_A\). Its
  offset is zero since the \(A\) fundamental is on
  \(L_B\) and the three effective forms are independent.
  Both duplicate offsets are nonzero and distinct.
  The effective readouts are all in \(E_A\), so the
  \(A\) doubled line is \(L_A\).
- At support two with proportional unsupported shapes
  the forms are \(P,Q,h+a,h+b\), with distinct offsets
  and independent unsupported readouts. Their sum
  lies on \(L_A\) because the effective mixed matrices
  are independent. The \(A\) doubled line is \(L_A\).
- At support two with independent unsupported forms,
  there is exactly one nonzero offset, on an unsupported
  readout on \(L_B\). If the \(A\) doubled line is
  \(L_A\), the scalar equations killing \(E_A\) give the
  earlier nonproportional support-two geometry:
  \(P,Q,P+d,h\), with the duplicate readout on \(L_B\)
  and the nonprincipal \(h\) readout on \(L_A\).
  If the doubled line is outside \(E_A\), projecting
  along it gives two clean pairs. The unsupported pair
  is \(u+d,v\), with readouts on \(L_B\) and
  \(L_B+\gamma e_0\) after matching their projections
  and normalizing, with \(\gamma\ne0\).
- If the \(A\) doubled rank is two, the shapes are
  \(P,Q,u+d,v\), with the offset readout on \(L_B\) and
  the other unsupported readout independent in \(I\).
  The shape \(u\) is bilateral since the \(B\) doubled
  output is bilateral. If \(v\) were one-sided, the
  scalar mixed cancellation on \(L_B\) would force
  \(u\) principal, contradicting mixed rank three.
  The same cancellation forces \(v\) nonprincipal.
  The shape \(u\) is outside the principal mean plane:
  membership in that reflected graph would make it a
  principal slot. Merging it with that slot would force
  all effective readouts into \(E_A\) and doubled rank
  one. In particular the two unsupported shapes in
  this case are independent.

#### Common rank counts for the offset-only branch

On either side the full simple tensor dimensions are four
for \(A\) and five for \(B\), because all rows are bilateral.
The quotient dimensions are two and three. For \(B\) with a
principal repeat, the quotient uses both \(S\) principal
tensors and the constant-channel tensor on \(z\); its
kernel is spanned by \(e_0\otimes z_{\rm side}\) and
\(L_B\otimes h_{B,\rm side}\). For a third repeat, the
quotient uses the two clean \(S\) principal tensors and
the constant tensor on \(z=h_B\); its kernel is
\(I\otimes\mathbb R z_{\rm side}\). The general off-diagonal
bound gives 32.

The projected \(A\) ranks in the off-diagonal kernel are
15 for support three, 14 for proportional unsupported
shapes, 13 for \(P,Q,P+d,h\), and 14 for each of the
outside-line and rank-two cases. The support-three split
has eleven same-orbit ranks, one nonradial square
restriction, and three \(B\) mixed ranks. The other
counts start with nine pair ranks and three \(B\) mixed
ranks. Proportional unsupported squares with distinct
offsets supply a nonradial quadratic and a nonzero linear
restriction. With \(P+d,h\), only the nonprincipal square
adds a rank, since \(P+d\) restricts to a constant. In
the outside-line and rank-two cases the homogeneous
unsupported square has a nonradial restriction and the
offset square has a nonzero linear restriction.

For a principal repeat, the projected \(B\) ranks are
13 in \(S\) and 14 in the constant direction. The sum
of the repeated input variations and the partner
variations give the usual nine same-orbit ranks in
\(S\); the third square adds one restriction and the
\(A\) mixed block adds three. For a third repeat, \(S\)
gets 14, since \(z,z^2\) add two independent restrictions
to the pair and the \(A\) mixed ranks. In either case the
constant projection gives all affine forms and the
products of the repeated shape with homogeneous linear
forms, of total dimension nine. Indeed the weighted
zeroth and first moments of an input variation on the
three repeated slots can be chosen independently, and
the two radial forms restrict independently on \(z=0\).
The two remaining squares add two restrictions there.
For a principal repeat the partner square and the
radial forms are independent on \(z=0\), and the
nonprincipal square is nonradial on the further pair
zero plane. A nonzero offset on the latter also gives
a linear restriction. For a third repeat the principal
squares and radial forms have independent restrictions
by the six-form calculation. Three \(A\) mixed ranks
give 14 in the constant direction.

The square copies on \(I\) give 18 ranks. The scalar
square intersections with zero \(B\) or zero \(A\)
mixed projection are denoted \(D_A,D_B\), respectively,
and have dimension six. The two \(B\) mixed-null
directions are the repeated square differences, giving
\(1,z\). Thus \(D_A\) is spanned by \(1,z\) and the four
\(A\) squares. The space \(D_B\) is spanned by the five
\(B\) squares and the scalar \(A\) mixed-null combination.
That last combination is obtained in the \(A\) channel
annihilating \(E_A\). Its nonzero \(A\) fundamental is
proportional to the \(B\) doubled function on \(L_B\).
In the formal \(B\) quadratic comparison, the remaining
terms of the combination are linear or constant: they
come from the \(A\) doubled output, which is a \(B\)
fundamental. Thus the homogeneous comparison for \(D_B\),
including radial forms, consists of the effective
triple's squares, its doubled function on \(L_B\), and
the radial forms. This is the comparison in the six-form
restriction calculation.

For a principal repeat, the affine inputs of the
standalone \(B\) third row on \(L_B\) give at least
three ranks beyond the earlier \(A\) variations and
square copies. Restricting to \(h_B=0\) forces any
homogeneous kernel multiplier to be proportional to
\(h_B\). In this comparison the \(A\) variations have
no homogeneous \(B\) quadratic part, since \(A\)
doubles are \(B\) fundamentals. The constant multiplier
gives a fourth rank whenever the pure \(h_B\) fundamental
on \(L_B\) is absent from the earlier directions.
The repeated slot changes by \(w\) and the partner
change by \(-z\) give the supported direction
\[
(R_0-V_w)zw+R_1w .
\]
The nonzero readout difference \(R_0-V_w\) is on \(L_B\)
by the effective triple's mixed trace equation. The
\(zw\) term gives one further rank by the six-restriction
calculation on \(h_B=0\).

For a third repeat the principal pair spin gives the
product \(P_BQ_B\) on \(L_B\). The uniform repeated input
changes with homogeneous multiplier \(g\) give
\(R_0zg+R_1g\), with \(R_0\) on \(L_B\).
On \(z=h_B=0\) the earlier comparison forms and the
principal product have six independent restrictions.
Consequently the principal product and the three
products with \(z\) modulo \(z^2\) give four ranks
beyond the square copies and earlier \(A\) inputs. They
are detected in the homogeneous \(B\) quadratic part
on \(L_B\).

#### Supported ranks for the \(A\) configurations

**Support three.** The scalar comparison \(D_A\) is
generated by \(1,z,P,P^2,Q^2,h^2\), where \(z\) is the
\(A\) doubled function. The \(h\) input on \(L_A\)
gives four ranks by the six restrictions on \(h=0\):
only a homogeneous multiplier proportional to \(h\)
can remain, and a constant multiplier would give
\(h\notin D_A\).
The two normalized split-slot syzygies with \(Q\)
give output factors \(2\ell L_A+\beta_i L_B\) times
\((P+a_i)Q\), with \(\ell\ne0\) and distinct \(\beta_i\).
The nonzero common \(L_A\) term follows from the effective
triple mixed trace; the nonzero difference along \(L_B\)
follows from the offset-weighted readout sum. One
syzygy adds a rank detected by its \(A\) skew on \(L_B\).
Combining them to cancel that skew leaves nonzero
\(L_A PQ\) modulo pure linear terms. It adds another
rank by the six restrictions, since the earlier
\(h\) products vanish on \(h=0\). The total \(A\)
support is six. In the principal-repeat \(B\) case
the pure \(h_B\) fundamental on \(L_B\) is still
absent. The first syzygy cannot enter such a combination
because of its \(L_B\) skew, and the second has only
pure \(A\) linear residues on \(L_B\). The other
supported \(A\) inputs are on \(L_A\). Thus the \(B\)
third input adds four and the repeat-partner syzygy
one. The rank counts for principal and third repeat,
respectively, are
\[
32+42+18+6+5=103,\qquad 32+43+18+6+4=103.
\]

**Support two with proportional unsupported shapes.**
The comparison \(D_A\) is generated by
\(1,z,h,P^2,Q^2,h^2\). Each \(h+a\) or \(h+b\) affine
input adds at least three ranks by the six
restrictions, since the homogeneous kernel multipliers
are proportional to \(h\) and the constant multiplier
uses at most one further dimension. The independent
unsupported readouts give six ranks, and there is
one more from the principal spin on \(L_A PQ\), by
restriction to \(h=0\).

For a principal repeat of \(B\) we also use the \(A\)
principal radial variation. Modulo its constant it
gives \(L_A R\), where \(R=Q_0(x)-r^2Q_0(y)\) and
\(Q_0\) is the first-axis doubled quadratic of \(A\).
It is independent of the previously counted \(A\)
directions and square copies. To see this, choose
the scale of the \(L_A\) vector to be the sum of
the duplicate readouts, so their first offset
moment is \(\eta L_B\) with \(\eta\ne0\).
To represent \(L_A R\), its zero \(L_B\) quadratic
component requires the two homogeneous input multipliers
to agree modulo \(h\), since restriction of the
comparison forms to \(h=0\) allows only \(h^2\) in
the kernel. Their common class \(\ell\) gives
linear residue \(\eta\ell\) on \(L_B\), modulo \(h\).
The only available scalar linear term in \(D_A\)
is \(h\), so \(\ell\) must be proportional to \(h\).
It would follow that \(R\) is in the homogeneous
comparison span plus \(PQ\). Its zero mixed matrix
forces the \(PQ\) coefficient to vanish by skew, the
\(h^2\) coefficient to vanish by symmetric off-diagonal
part, and the \(P^2,Q^2\) coefficients to vanish by
the two mixed diagonal entries. Thus \(R\) would be
proportional to \(z\) modulo radials, which is false:
the left doubled code of \(z\) has a nonprincipal
component. This gives eight \(A\) ranks in the
principal-repeat case. Counting only the guaranteed
three \(B\) third-input ranks and one syzygy there,
the two counts are
\[
32+41+18+8+4=103,\qquad 32+42+18+7+4=103.
\]

**Support two with forms \(P,Q,P+d,h\).** The
comparison \(D_A\) is generated by
\(1,z,P,P^2,Q^2,h^2\). The \(h\) input on \(L_A\)
gives four ranks by the usual restriction. The
\(P+d\) input on \(L_B\) gives at least three:
linear parts force its homogeneous kernel multiplier
to be proportional to \(P\). The principal spin
has nonzero \(L_A\) component by the effective
trace relation and gives one more rank via \(PQ\)
on \(h=0\). The supported \(A\) count is eight.
For a principal \(B\) repeat the pure \(h_B\)
fundamental on \(L_B\) is still absent. Representing
that function would force the \(P+d\) input's
homogeneous multiplier to be proportional to
\(P\) by linear comparison. It could then have
no skew on \(L_B\). The principal spin has nonzero
\(L_B\) skew, because its readout difference is
the effective trace difference on \(L_A\) minus the
unsupported readout on \(L_B\). Thus the spin
coefficient must be zero. The remaining \(A\)
directions and squares can only supply \(z\) as a
pure \(B\) fundamental on \(L_B\). Hence the \(B\)
third input adds four and the syzygy one. The
counts are
\[
32+40+18+8+5=103,\qquad 32+41+18+8+4=103.
\]

**Outside-line doubled rank one.** The \(A\) unsupported
pair \(u+d,v\) has readouts \(L_B,L_B+\gamma e_0\).
Here \(D_A=\operatorname{span}\{1,u,P^2,Q^2,u^2,v^2\}\):
the B doubled function is proportional to \(u\),
and the \(A\) mixed-null combination already supplies
\(z\) after removing the \(u\) term. The two input comparisons
of the earlier outside-line case give six supported ranks.
For a principal repeat the off-diagonal rank sharpens
to 34. In the basis \(e_0,L_B\), an intersecting tensor
from the \(A\) I-side span would have the companion
of its \(v\) term parallel to \(z_{\rm side}\) from
the \(e_0\) constraint and to \(h_{B,\rm side}\) from
the \(L_B\) constraint. Those are independent, so
only the \(u\) term survives, and each intersection
has dimension one. The pure \(B\) fundamental \(h_B\)
on \(L_B\) does not belong to the earlier supported
directions: the \(u+d\) affine product must use
homogeneous multiplier proportional to \(u\) if it
has no linear \(A\) part outside \(u\), and the only
pure \(B\) fundamental in \(D_A\) is \(z\).
Thus the \(B\) third input gives four. For a third
repeat the off-diagonal rank used is 32. The \(A\)
principal rotation gives \(e_0 PQ\), which is
independent of its previous supports. Indeed in
the unsupported readout basis \(e_0\) has nonzero
\(L_B\) coordinate, and the same \(u+d\) linear
comparison forces a multiplier proportional to
\(u\), with no mixed skew, whereas \(PQ\) has one.
This gives seven \(A\)-supported ranks in the
third-repeat case. The counts are
\[
34+41+18+6+4=103,\qquad 32+42+18+7+4=103.
\]

**Rank-two \(A\) doubles.** The forms are \(P,Q,u+d,v\)
and \(B\) repeats a principal with \(\delta\ne0\).
Here \(D_A\) is generated by
\(1,z,P^2,Q^2,(u+d)^2,v^2\). It has no pure \(A\)
fundamental. Indeed the only \(A\) scalar mixed-null
combination is its \(L_B\) channel, and its doubled
part contains a nonzero \(h_B\) component from the
standalone \(B\) offset. The two pure directions
of the \(B\) square span give only \(1,z\), so that
component cannot be removed.

The \(u+d\) variations add four ranks. Linear
comparison forces the homogeneous kernel multiplier
to be proportional to \(u\). The coefficient of
\(u^2\) in the homogeneous comparison is unique:
an equality expressing it through the other
homogeneous comparison forms would give \(u\in D_A\)
by the shifted square, contrary to the preceding
fact. Thus the affine kernel consists only of
multipliers of \(u+d\). The \(v\) variations add
at least three. Its constant multiplier must vanish
by linear comparison. Of the at most seven
homogeneous comparison forms including radials,
the five \(P^2,Q^2,z\) and the two radial forms
restrict independently on \(v=0\). This is the
six-restriction calculation for \(P,Q,v\) in the
\(L_A\) doubled channel, where the \(u\) readout
has no component. So at most two homogeneous
multipliers can be in the kernel.

The principal spin adds one supported rank.
Its readout difference has nonzero \(L_B\)
component in the unsupported readout basis by
the mixed trace relation and bilaterality of \(u\).
On \(L_B\) an affine multiplier of \(u+d\) with
no \(A\) linear part outside \(u\) must be
proportional to \(u\) in its homogeneous part.
It cannot produce the mixed-skew component of
\(PQ\) there. The \(A\) support is thus eight.
The three homogeneous \(B\) third-input ranks
and one repeat-partner rank give
\[
32+41+18+8+3+1=103.
\]

All cases use successive ranks in the off-diagonal
projection, then the quotient along \(I\) in its kernel,
then the supported directions. This proves
\(\lambda\ge103/2\) throughout \((4,5,0)\).

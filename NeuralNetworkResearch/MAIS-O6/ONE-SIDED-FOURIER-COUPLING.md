# Jacobian rank for one-sided output coupling at width nine

Consider an order-five, width-nine single-frequency exact fit with four neurons in each nonzero frequency orbit and one constant neuron. Let $U_k$ be the span of the output columns for orbit $k$, and write $E_k$ for the two-dimensional target output space from that orbit. Suppose that one $U_k$ has dimension three and the other dimension two. Then every such fit has
$$
\operatorname{rank}J\ge104,qquad \lambda\ge52.
$$
The conclusion also holds for arbitrary nonzero coupling amplitudes. The [uncoupled case](UNCOUPLED-FOURIER-LEARNING-COEFFICIENT.md) treats the separate situation $U_k=E_k$ for both orbits. The case in which both $U_k$ have dimension three is outside this proof.

## 1. The only possible one-sided coupling

The two orbit spans contain $E_1$ and $E_2$ respectively, so their sum has dimension at least four. It cannot have dimension five. The [$4+4$ exclusion](SINGLE-FREQUENCY-OCCUPANCY.md#counts-44-with-no-constant-units) derives a contradiction from that dimension using just the mixed and nonconstant pure Fourier terms, and these terms are unchanged by the presence of a constant unit. More explicitly, when a four-unit orbit span of dimension at most three and a two-dimensional orbit span sum to dimension five, their intersection is zero. All nonconstant pure contributions then vanish within each orbit separately. The clean four-unit lemma gives output span dimension two in both, a contradiction.

Relabel the orbits so the first is the one with an extra line, and denote the other by the second orbit, applying the same labels to the target spaces. Thus
$$
U_1=E_1\oplus L_2,\qquad U_2=E_2,
$$
where $L_2$ is a line in $E_2$. At each nonconstant pure frequency, the fundamental from one orbit cancels the doubled harmonic from the other. Each of those two contributions therefore has output in $L_2$. Projecting the first orbit modulo $L_2$ makes it a clean four-unit block with its original two-dimensional mixed target. By the [clean-block lemma](SINGLE-FREQUENCY-OCCUPANCY.md#a-clean-four-unit-block), it has two output-line pairs after projection and all four of its preactivation constants are zero.

Use independent per-unit rescalings to make the projected output columns identical within each such pair. The left vectors within a pair then form an orthogonal basis times a scalar, as do the right vectors, and their relative map is a positive multiple of a reflection. This follows from the vanishing doubled terms as in the [uncoupled rank proof](UNCOUPLED-FOURIER-RANK.md#paired-structure). Pair coordinates below always use this normalization.

The four output coefficients of the first orbit along $L_2$ are in its mixed kernel because its mixed target lies in $E_1$. This coefficient vector is nonzero because $\dim U_1=3$. Therefore its four mixed products have span dimension precisely three. Within each pair the two coefficients of that kernel vector are opposite and nonzero. To see this, project the products into the two-dimensional target plane. The mixed pair sums there are two independent directions, while the pair differences lie in the complementary two-plane. The two differences are nonzero and parallel in the rank-three case. This forces the kernel vector to be supported on both pairs' differences.

Consequently the first orbit sends a single nonzero mixed-null pure vector into $L_2$, at the second orbit's fundamental frequency. Both the left and right components of this vector are nonzero by the [mixed-null ratio formulas](UNCOUPLED-FOURIER-LEARNING-COEFFICIENT.md#1-a-ratio-for-the-mixed-null-term). The doubled harmonics of the second orbit vanish because the first orbit has no fundamental terms. Thus the second orbit has two paired output lines in $E_2$, again by the clean four-unit lemma. For each output line its fundamental terms, from its two preactivation constants, run in its mean plane. These two planes have zero intersection since they are graphs of nonproportional reflections times positive scalars. If $L_2$ were neither output line, the same nonzero pure vector would have to lie in both mean planes to be canceled by the two pairs. Therefore $L_2$ is an output line of the second orbit and the first orbit's mixed-null pure vector lies in its corresponding mean plane. Call this pair the receiving pair. Its preactivation constants are not both zero. The other pair in the second orbit has zero constants.

The constant output column has nonzero constant output projection, so it is linearly independent of $E_1\oplus E_2$. Use its span and the four paired output lines in $E_1$ and $E_2$ as five scalar channels; in $E_1$ the two basis directions are the projected pair columns. A first-orbit input derivative contributes to its projected scalar channel and may also contribute into the receiving channel. A second-orbit input derivative contributes only to its own scalar channel. Output-column perturbations can be placed in any scalar channel independently.

One may continuously scale the extra $L_2$ components of the first-orbit columns and the receiving pair's constants by the same factor, holding all nonconstant Fourier coefficients fixed. The resulting pure terms still cancel, mixed terms remain unchanged, and the changed constant term is absorbed in the constant neuron's column. This gives an exact family from the one-sided coupled fit to an uncoupled fit with a landing. The rank argument below holds directly at each nonzero member of this family.

## 2. Ranks in the channels other than the receiver

Write $r_2\in\{3,4\}$ for the receiving orbit's mixed span dimension. In the channel of the constant output column, the constant neuron's input derivatives give all nine additive directions. Output-column changes there add $3+r_2$ more ranks after projection to the two diagonal mixed blocks. This channel can be generated without contributions elsewhere, giving $12+r_2$ ranks.

Project each first-orbit channel along the receiving channel, so the projected pair's input derivatives appear in just its scalar channel. The [uncoupled scalar calculation](UNCOUPLED-FOURIER-RANK.md#one-nonconstant-scalar-output-channel) supplies eight off-diagonal mixed directions, nine within-orbit and constant directions, and at least one other-pair square direction. These $18$ ranks are unaffected by this projection since there are zero preactivation constants in both first-orbit pairs. The second orbit's four squared preactivations, used as output derivatives, give $r_2$ independent projections to its diagonal mixed block. If $r_2=3$, their mixed-null combination has a nonzero pure double-frequency vector in the first orbit. The receiver's nonzero preactivation constants do not change that vector: they add terms in the fundamental frequency of the second orbit and constants. This pure first-orbit vector lies in at most one of the first orbit's two distinct mean planes. Therefore in at least one of the projected channels it adds an independent direction. Summing, the two projected first-orbit channels give at least $36+2r_2+\mathbf 1_{r_2=3}$ ranks.

In the second orbit's nonreceiving channel, its own pair has zero preactivation constants. Its eight off-diagonal mixed directions and nine within-orbit and constant directions again give $17$ ranks. Retain one output derivative from a receiving-pair square. The quadratic part of its restriction to the nonreceiving pair's zero plane is nonradial, because the two pairs' relative orthogonal reflections are nonproportional. This adds one direction independently of the mean plane. The four first-orbit output derivatives into this channel contribute three directions in their mixed block, and their mixed-null vector also adds one. For the last claim, that pure vector lies in the receiving mean plane, which meets the nonreceiving mean plane only at zero. It cannot be absorbed by the selected receiving square either: any nonzero coefficient on that square would leave the nonradial quadratic restriction, whereas the mixed-null vector is purely fundamental. This gives at least $22$ ranks in the nonreceiving channel. The directions used here have no component in the other channels.

## 3. Extra affine directions in the receiving channel

This channel can be generated using its own pair's input derivatives, output derivatives into this line, and a rotation of one source pair that vanishes after projection to the first-orbit channels.

Write $A,B\in\mathbb R^2$ for the left and right harmonic-value variables of the second orbit. For the receiving pair an orthogonal change in the two equations defining its common zero plane makes their affine equations
$$
a A+bF^\top B+d=0
$$
with $a,b>0$, $F$ a reflection, and $d\ne0$. The two input derivatives within this orbit span precisely the polynomials of degree at most two vanishing on this affine plane. Indeed these polynomials are the two affine preactivation forms multiplied by arbitrary affine forms. The span has dimension nine, since restriction from all $15$ polynomials of that degree to the affine plane has a six-dimensional image. Adding the constant from the constant neuron's output derivative gives dimension ten before evaluation.

Evaluation on the input grid kills precisely the two identities $\|A\|^2-1$ and $\|B\|^2-1$ in this formal polynomial space. The linear frequencies and their doubles are distinct, and the four mixed products are independent of both sets of pure terms, so there are no further relations. On the affine plane, $\|A\|^2$ restricts to a radial quadratic plus a nonzero linear term along $Fd$, whereas $\|B\|^2$ is purely radial. No nonzero combination of the two identities restricts to a constant. Thus the ten directions above remain independent after evaluation.

Now add both output derivatives from the nonreceiving pair's squares. Its zero-mean preactivation forms, up to an orthogonal change of its two coordinates, restrict to
$$
RB-\frac{a'}a d,
\qquad
R=b' F'^\top-\frac{a'b}{a}F^\top,
$$
where $a',b'>0$ and $F'$ is a reflection nonproportional to $F$. The matrix $R$ is a nonzero scalar times an orthogonal matrix, since the difference of two such weighted reflections has that property in two dimensions. Hence the two restricted affine forms, also before the orthogonal change, have orthogonal gradients of equal nonzero norm. A combination of their squares with radial quadratic part must give the two squares equal coefficients. Their sum has linear term proportional to
$$
R^\top d=b'F'd-\frac{a'b}{a} Fd,
$$
which is not parallel to $Fd$: the composition of the two nonproportional reflections rotates through an angle other than $0$ or $\pi$ and sends any nonzero vector to a linearly independent vector. This sum cannot be absorbed by the trace identities and the previous constant and vanishing polynomials. Thus the two squares add two ranks independently. This provides twelve directions in the receiving orbit's own frequencies and the constant.

The eight input variations of the receiving pair in the first orbit have independent projections to the two off-diagonal mixed blocks, by the same basis argument as in the uncoupled calculation. Adding the three diagonal mixed ranks from the first orbit's squared preactivations gives $23$.

There is one further independent direction. Rotate the two first-orbit preactivations of one normalized pair infinitesimally into one another, with its output columns fixed. Its contribution to the projected first-orbit output is zero, since the two columns there coincide. Its contribution in the receiving channel is a nonzero multiple of the product of the two preactivations, since their $L_2$ coefficients are opposite and nonzero. In the first orbit's diagonal mixed block, the matrix of this product is proportional to
$$
x_1 y_2^\top+x_2 y_1^\top.
$$
It is perpendicular in the complementary mixed two-plane to $x_1 y_1^\top-x_2 y_2^\top$. For example, choose the left frame as the coordinate basis and the reflected right frame as $(e_1,-e_2)$ after a right rotation. These two directions are then the quarter-turn matrix and the identity, respectively. The common complementary direction in the three-dimensional first-orbit mixed span is the latter direction. Thus this rotation adds a fourth independent direction in that block. The receiving channel has rank at least $24$ using directions whose projections to all other channels vanish.

These two affine-square increments and the one rotation increment are present at every nonzero coupling amplitude. In particular the argument does not rely on rank semicontinuity along the family from the uncoupled point.

## 4. Summing the channels

The constant and nonreceiving channels can be generated separately. The two first-orbit channels may have receiving-channel components, but their projected rank adds to the rank of the directions supported in the receiving channel. The bounds give
$$
\operatorname{rank}J\ge
(12+r_2)+(36+2r_2+\mathbf 1_{r_2=3})+22+24
=94+3r_2+\mathbf 1_{r_2=3}.
$$
This is $104$ for $r_2=3$ and $106$ for $r_2=4$. The ordinary regular-coordinate lower bound for a squared residual loss gives $\lambda\ge\operatorname{rank}J/2\ge52$.

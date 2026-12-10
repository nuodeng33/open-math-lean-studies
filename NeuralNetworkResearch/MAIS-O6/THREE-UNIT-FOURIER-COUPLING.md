# Doubled-output restrictions for the three-unit frequency cases at width nine

Consider an exact order-five, width-nine fit whose active units are all
single-frequency. Use the orbit and output-plane notation of the
[occupancy proof](SINGLE-FREQUENCY-OCCUPANCY.md). Suppose orbit \(k\)
contains three units, and the other orbit \(\ell\) contains five or six.
Write \(U_\ell\) for the span of the latter orbit's output columns and let
\[
I=E_k\cap U_\ell .
\]
The combined left and right doubled pure output of the three-unit orbit
has rank exactly one in both occupancies. If \(I\) is a line, the
case \((3,5,1)\) has \(U_\ell=E_\ell\oplus I\), while the case
\((3,6,0)\) has \(\dim U_\ell=4\). For \((3,6,0)\), at most four of the
six preactivation offsets in orbit \(\ell\) are nonzero. The arguments
below give \(\lambda\ge103/2\) throughout both \((3,6,0)\) and
\((3,5,1)\), with \(\lambda\ge52\) for the \((3,6,0)\) plane
intersection. The \((3,5,1)\) line intersection includes
[exact rank-101 slot landings](#exact-interior-rank-101-witnesses),
whose lower bound uses two quadratic normal terms.

## The three-unit orbit

Its mixed span has dimension three and its output span is \(E_k\), as in
the occupancy proof. Its three mixed rank-one matrices lie in a
hyperplane containing the trace-free symmetric plane. Its annihilator
is a nonzero combination of \(I_2\) and the quarter-turn. A common
rotation of the right Fourier plane therefore gives \(y_j=r_jx_j\) with
\(r_j\ne0\), and preserves the trace-free symmetric target plane. The
three projective directions of \(x_j\) are distinct, since otherwise the
mixed span would have dimension at most two. Vanishing of the mixed
trace gives \(\sum_j r_j\|x_j\|^2 V_j=0\). All coefficients are nonzero,
so every two of the \(V_j\) are independent.

The doubled pure output is nonzero by the clean-block proof already
given for three units. In an exact fit all pure outputs of orbit \(k\)
must be canceled by orbit \(\ell\), and hence lie in \(I\). In particular
\(I\ne0\). Suppose the combined doubled output lies in a line. Choose a nonzero
functional on \(E_k\) annihilating that line. In this scalar channel the
doubled pure terms vanish and the mixed trace-free term is nonzero. The \(4\times4\) symmetric
quadratic form with rows \((x_j,y_j)\) then has even rank: the left and
right diagonal blocks are scalar, and the mixed block has equal
nonzero singular values. The three preactivation rows are independent.
Otherwise their projection onto the left plane would be bijective,
giving \(y_j=Mx_j\) for one linear map \(M\). Three distinct eigenlines
would force \(M=rI_2\), so a scalar left quadratic block in the
chosen channel would also force a scalar mixed block. This contradicts
the trace-free mixed term.

The even rank of the scalar quadratic form is consequently exactly
two, with exactly two nonzero scalar output coefficients. Label their
units first and second. The left and right columns on the two surviving
units are independent, and vanishing of each doubled term makes the
two vectors on that side orthogonal with equal weighted squared norms.
The mixed trace then gives \(r_1=-r_2\). If \(I\) is a line, the same functional also kills the pure fundamental
terms; left independence then forces the first two offsets to be zero.
The third output column spans the doubled-output line. Conversely,
an orthogonal pair with opposite equal ratios in this three-unit
configuration gives a scalar channel with zero doubled terms by
annihilating the third output column.

## Clean projected equations for the larger orbit

Project the output along \(E_k\) and write \(\bar V_j\) for the projected
columns of orbit \(\ell\). All nonconstant pure terms vanish in this
quotient. In particular, for each projected output functional \(f\),
with \(\nu_j=f(\bar V_j)\) and \(z_j=(x_j,y_j)\),
\[
\sum_j \nu_j d_j z_j=0.
\]
Let \(Z\) have rows \(z_j\) and let \(Z_D\) retain the rows in the support
\(D=\{j:d_j\ne0\}\). The clean quadratic form in any scalar channel has
the two scalar diagonal blocks and trace-free mixed block described above.
For a generic channel its rank is four, by the clean-block determinant
argument applied to a two-dimensional family of mixed target slices.
Thus \(\operatorname{rank}Z=4\). If \(B\) denotes the span of the projected
columns with \(j\in D\), the displayed equation gives
\[
\dim B+\operatorname{rank}Z_D\le |D|.
\]
This follows by taking the rank of the row functional map
\(f\mapsto (d_j f(\bar V_j))_{j\in D}\), whose image lies in
\(\ker Z_D^\top\).

In the five-unit case, the dimension formula forces
\(\dim U_\ell-\dim I\ge2\). If \(I\) is a line and \(\dim U_\ell=4\),
the projected output has dimension three and the mixed span has
dimension three. The [five-unit argument in the occupancy proof](SINGLE-FREQUENCY-OCCUPANCY.md#counts-35-with-no-constant-units)
uses only those dimensions, the common right rotation and the clean
pure equations. It gives zero offsets in orbit \(\ell\), which would
leave the nonzero doubled terms of orbit \(k\) uncanceled. It applies
here regardless of the extra constant unit.

Suppose now that the five-unit case has \(I=E_k\). Then
\(U_\ell=E_k\oplus E_\ell\) and the mixed span has dimension three.
After a common right rotation every bilateral row therefore has
\(y_j=r_jx_j\). For rows with \(x_j\ne0\) and \(y_j=0\), use \(r_j=0\).
The quotient has dimension two. If a projected column is zero, the
remaining four form a clean block and their offsets vanish. Their fundamentals can then have output rank at most one. This is
insufficient if the triple has rank-two doubled output.

If all five projected columns are nonzero, the clean fundamental
equations force all offset-bearing output columns onto one line
since \(\dim\ker Z^\top=1\). There cannot be just one such column.
There cannot be four or five either, since a nonzero functional
killing that line would leave at most one mixed rank-one term.
With two nonzero offsets their \(Z\) rows are proportional; their
combined fundamental output rank is again at most one. With three
nonzero offsets, their \(Z_D\) rows have an all-nonzero linear dependence
and span at most two dimensions. The obstruction below excludes the
last case whenever the mixed span has dimension three.

In the six-unit case the quotient output has dimension three by
exactness and the absence of a constant unit. It consists of a
two-dimensional mixed target plane and the independent constant
output direction. There cannot be six nonzero offsets because
\(Z\) has rank four but the projected output map has a kernel
of dimension three. If five offsets are nonzero, \(Z_D\) has
rank three, since the one omitted row can increase rank by at
most one. Thus \(\dim B\le2\). An output functional annihilating
\(B\) would leave at most one zero-offset unit. A scalar target slice
is either genuinely mixed of rank two or a nonzero constant. A single
zero-offset nonconstant square can realize neither: with bilateral
coefficients its mixed block has rank one, and a one-sided nonzero
coefficient gives a nonzero doubled harmonic. Hence \(|D|\le4\).

Suppose \(|D|=4\) in the six-unit case, and that the mixed span of
orbit \(\ell\) has dimension three. Then \(B\) has dimension two.
Indeed, if its annihilator had dimension at least two and its mixed
image there were two-dimensional, the two remaining units could
not span that plane with rank-one mixed matrices. If its mixed
image there had dimension at most one, the annihilator would contain
the pure constant functional and a nonconstant functional. To
realize a nonzero constant by two zero-offset units requires that
both units be one-sided on the same side. To see this, two
canceling nonzero rank-one mixed terms force parallel left and
parallel right directions. Vanishing of both doubled terms then
forces their left and right traces to vanish as well, giving zero DC.
One bilateral term alone cannot have zero mixed term. For one-sided
units on opposite sides, their nonzero doubled terms cannot cancel.
Thus the two units realizing a nonzero constant could not also
realize the mixed target of the other annihilator functional.

If the one-dimensional annihilator of \(B\) is pure constant, the two
remaining units are consequently one-sided on the same side. The four
offset-bearing units must supply the entire two-dimensional mixed
target plane. Since \(\operatorname{rank}Z_D\le2\), both left and right
spans are two-dimensional and \(y_j=Mx_j\) for one linear map \(M\).
All these rows are nonzero, so they are bilateral. If \(M\) is
nonscalar, there are at most two projective directions, whose
rank-one forms cannot span the trace-free mixed target plane. If
\(M=rI_2\), the doubled equations on the side not used by the
two complementary units force the trace-free mixed target to
vanish. Both conclusions contradict exactness. Hence the
annihilator of \(B\) has nonzero mixed target in this case.

## A paired obstruction when the mixed span has dimension three

The following obstruction applies both to three offset-bearing rows
among five units and to four offset-bearing rows among six units
under the conditions just described. The projected span \(B\) of
their output columns has codimension one, their \(Z_D\) span has
dimension at most two, and a quotient functional annihilating \(B\)
has nonzero mixed target. The remaining two units form a clean pair
in that quotient. Normalize their left vectors to be orthogonal
unit vectors \(x_+,x_-\). Write their right vectors as \(r x_+,-r x_-\)
and their projected output columns as \(W+L,W-L\), where \(L\in B\)
and \(W\notin B\). This normalization follows from the scalar
clean equations and vanishing of the mixed trace. Put
\(Q=x_+x_+^\top-x_-x_-^\top\). The pair's mixed trace-free term
is \(rW\otimes Q\); its mixed term in \(B\) is \(rL\otimes I_2\).
Its left doubled term in \(B\) is \(L\otimes Q\). As the full left
doubled term vanishes, the offset-bearing group has summed left
trace-free quadratic term \(-L\otimes Q\).

If the left span of the offset-bearing group has dimension at most one,
its mixed matrices are all symmetric multiples of a single rank-one
projector, as are its left quadratic matrices. If their trace-free
direction is parallel to \(Q\), the full mixed trace-free target has
only one direction. If their direction is not parallel, the left
doubled equation forces \(L=0\), and the mixed trace equation forces
the offset-bearing group's rank-one mixed term to vanish. Both are
impossible.

With left span two, the rank bound on \(Z_D\) gives \(y_j=Mx_j\)
for one linear map \(M\). If \(M\) is scalar, the group's trace-free
mixed term is a scalar multiple of its left doubled term and cannot
give a direction independent of \(Q\). Otherwise there are at most
two projective left directions. When there are three offset-bearing
rows and they all have nonzero projected output on the same line,
the fundamental equation gives a dependence with three nonzero
coefficients. For only two directions among those rows, the two repeated
rows are proportional as vectors \(z_j\), so any dependence has zero
coefficient on the singleton. This is a contradiction.

In the four-row case, sum the normalized output contributions
\(U_t=\sum_{j\in t}\|x_j\|^2\bar V_j\) on each projective type \(t\), and
let \(Q_t\) denote its unit trace-free direction. The left doubled term
is proportional, with the same factor on both types, to
\(\sum_t U_t\otimes Q_t\); the mixed trace-free term replaces \(U_t\)
by \(r_tU_t\). If only one \(U_t\) is nonzero, the left doubled equation
forces its direction to be parallel to \(Q\), so no independent mixed
direction is supplied. If both are nonzero, the fundamental equation
splits between the two independent row directions \(z_j\).
Each type must therefore contain at least two rows, and each type
contains exactly two. Within each type, the two projected columns
are proportional, since both offsets are nonzero. Their two type
lines are independent because they span the two-dimensional \(B\).
Applying either output coordinate in these type lines to the left
doubled equation forces each \(Q_t\) to be parallel to \(Q\).
Again the target requires a second mixed direction. This completes
the obstruction.

## What the argument excludes

In \((3,5,1)\) with \(I=E_k\), the paired obstruction eliminates
three nonzero offsets. The other possibilities force the triple's
combined doubled output to have rank one. In \((3,6,0)\), let
\(I=E_k\), so \(U_\ell\) has dimension five and the mixed span has
dimension three. If the triple's doubled output has rank two then
there must be at least two nonzero offsets. With exactly two their
\(Z_D\) rows must be independent, so their projected columns vanish.
The remaining four cannot be a clean block spanning the three-dimensional
quotient output. With exactly three nonzero offsets, ranks zero or one
of \(Z_D\) cannot give rank-two fundamental output. Rank three leaves
only three nonzero columns in the quotient and is impossible. With
rank two, annihilate their at most one-dimensional projected output
span. If the remaining functional space has mixed image of dimension
two, a generic clean slice would require rank four from the three
remaining rows. Otherwise it contains a pure constant functional and
a mixed slice of dimension one. Writing the clean scalar blocks as
\(\alpha(f)I_2,\beta(f)I_2\), its determinant must vanish, forcing
\(\alpha(f)\beta(f)\) to be a nonzero constant times the square of the
single mixed coordinate. Both block traces then vanish in the pure
constant channel, contrary to its nonzero DC because the three surviving
offsets are zero. For four nonzero offsets the paired obstruction above
applies. Together with the nonzero doubled output of any three-unit group, this
gives doubled-output rank exactly one in both occupancies.

The distinction between the line of doubled output and the full span
intersection \(I\) matters. The calculation above excludes doubled
rank two even if \(I\) is two-dimensional. It does not on its own
exclude \(I=E_k\) with doubled rank one. In that case the scalar
functional annihilating the doubled line need not annihilate
the triple's fundamental output unless a separate argument gives
that containment.

## Two projected pairs in the five-unit line case

Suppose \((3,5,1)\) has \(I\) a line and that the larger orbit has
three-dimensional mixed span. We have shown that \(U_\ell=E_\ell\oplus I\).
If a column has zero projection, the other four form a clean block and
hence have the projected two-pair structure. Otherwise there must be
exactly two nonzero offsets, because three were excluded and the
rank-one doubled output from the triple needs cancellation. Their
preactivation rows are proportional. Rescaling those rows makes their
common linear part \(z\) identical. Let \(a,b\) be the two rescaled
offsets and \(v_1,v_2\) their projected output columns. Then
\(av_1+bv_2=0\), and their sum is
\[
 v_1(z+a)^2+v_2(z+b)^2
 =(v_1+v_2)z^2+a^2v_1+b^2v_2.
\]
The coefficient \(v_1+v_2\) is nonzero. Otherwise \(a=b\) and their
entire projected contribution would vanish, leaving a clean fit of
the mixed target with only three units. Thus replacing the split
pair by one unit with zero offset and treating its constant separately
gives four units to which the clean-block proof applies. In either
case the projected columns in this five-unit group lie on two lines.
This supplies projected scalar channels, while leaving the effects
of coupling into \(I\) to be checked.

## Cross-orbit Jacobian ranks when \(I\) is a line

For a group let \(S_x\) be the span of \(V_j\otimes x_j\), and use
\(S_y\) for the right side. Write \(s_x,s_y\) for their dimensions in
orbit \(\ell\), and \(\bar s_x,\bar s_y\) for their dimensions after
projection along \(I\). In the three-unit group both such side spans
have dimension three. Their intersections with the \(I\)-channel
are exactly the single factor \(V_3\otimes x_3\) or \(V_3\otimes y_3\):
in the quotient the other two sides are independent. The derivative
projections to the two off-diagonal mixed blocks therefore have
combined rank
\[
12+s_x+s_y+\bar s_x+\bar s_y.
\]
Indeed each block has a six-dimensional contribution from the
triple and a \(2s_{\rm side}\)-dimensional contribution from the
larger group. Their intersection is the corresponding
\((s_{\rm side}-\bar s_{\rm side})\)-dimensional kernel tensored
with the fixed opposite-side vector of the third triple unit.

In any exact frequency group, if \(U_x\) is the span of the output
columns with nonzero left vector, then \(\dim S_x\ge\dim U_x+1\).
Otherwise choose a coordinate on the left plane nonzero on all nonzero
\(x_j\). Evaluation there would identify \(S_x\) with the graph of
an endomorphism of \(U_x\). The columns associated with different
left directions would lie in distinct eigenspaces, whose sum is
direct. An output functional isolating one such eigenspace has
mixed rank at most one and therefore has zero mixed target.
Summing these functionals would make the entire target mixed
plane zero. The claim applies also to a quotient retaining the
two-dimensional mixed target plane, and the right-side version
is the same. In particular, with no one-sided rows the line
branches give cross-orbit ranks at least 26 for \((3,5,1)\) and
30 for \((3,6,0)\).

The scalar \(E_k/I\) channel has Jacobian rank at least 21 with a
constant neuron, or at least 20 without one. The two surviving
neurons are a clean pair with zero offsets. As in the
[scalar-channel calculation](UNCOUPLED-FOURIER-RANK.md#one-nonconstant-scalar-output-channel),
they give eight off-diagonal mixed ranks and nine same-orbit and
constant ranks when a constant derivative is supplied. Without
such a derivative the latter count drops by at most one.
The third neuron's square adds one. On the pair's common linear
zero plane, its linear part is nonzero because its \(x\) direction
is neither of the pair's projective directions and the pair's
relative map is a scalar times a reflection with those eigendirections.
The restriction of its square thus has a nonradial quadratic term,
which is independent modulo the two squared-length identities.
Finally the other orbit's output derivatives give at least three
ranks detected by its diagonal mixed block. This counting is in
the single projected channel, so its eight off-diagonal ranks
must not be added to the preceding full cross-block count.

## Projected rank for the split pair

In the five-unit line case with a split pair, project the full output
modulo \(I\). In the scalar channel of the split pair, the difference
between the two preactivations \(z+a,z+b\) is a nonzero constant.
Consequently their input variations in this orbit give all affine
directions in addition to \(z\) times arbitrary affine forms. The
other slot in the pair contributes its linear form \(z_2\) times
arbitrary affine forms. Let \(L\) be the common linear zero plane of
\(z,z_2\). Thus the channel contains all affine directions and all
homogeneous quadratics vanishing on \(L\). Restricted to \(L\), the
two squared-length identities are multiples of the same radial
quadratic modulo constants, so the quotient of the evaluated
same-orbit sector has dimension two.

This quotient is supplied by the difference of the split slots'
variations in the opposite orbit. Use the two variables of the left
table or the two of the right table. After scaling by the projected
output coefficients, the difference has canceled off-diagonal
mixed part and gives \((a-b)\) times an arbitrary pure harmonic
of the other orbit. Those are the doubled-frequency variables of
the original orbit. On either side their restrictions to \(L\)
give both trace-free quadratic directions. Thus all 13 dimensions
in the same-orbit sector (including the constant and both sets of
pure terms) are present. The clean pair gives eight off-diagonal
mixed directions. Output derivatives in the other orbit project to
three independent diagonal mixed directions there. This gives 24
ranks in the split scalar channel.

In the other, zero-offset pair's scalar channel, the usual 17
within-orbit, off-diagonal and constant directions are available.
The two split squares restrict on this pair's zero plane to
\((l+a)^2,(l+b)^2\) with \(l\ne0\), because the pair maps defining the
two zero planes are nonproportional scalar multiples of reflections.
Their common quadratic part is nonradial. Their difference has
nonzero linear part, while the prior linear directions vanish on
this plane. This adds two ranks independently modulo the restrictions
of the trace identities. The other orbit's diagonal mixed block
adds three more, giving 22 ranks. Together with the 21 in \(E_k/I\)
and the 15 in the constant neuron's channel, the quotient Jacobian
has rank at least 82.

The quotient rank does not count the directions supported in \(I\).
The following proof counts those directions and treats the points of rank 102.

## Learning-coefficient bound for the split-pair line branch

Consider the \((3,5,1)\) line case with five-unit mixed span of
dimension three and nonzero projected columns in the split-pair
configuration above. In this branch \(\lambda\ge103/2>205/4\).
The zero-projection-column configuration and the other three-unit
branches are outside this bound.

### Coordinates and exactness

Call the three-unit orbit \(A\) and the five-unit orbit \(B\).
In the Jacobian calculations, scale each actual input perturbation
by \(1/2\) to absorb the derivative factor of the square.
On each orbit use the common right rotation making the mixed
rank-one matrices symmetric. This preserves the symmetric
trace-free target plane. Let \(e\) be the third \(A\) readout,
so \(I=\mathbb R e\). Normalize the homogeneous pair and third
forms to
\[
 P=x_1+r y_1,\qquad Q=x_2-r y_2,\qquad
 h+d,\qquad h=h_L+h_R,\quad h_L=n\cdot x,\quad h_R=t n\cdot y ,
\]
where \(n=(c,s)\) is a unit vector, \(cs\ne0\), and \(rt\ne0\).
The pair readouts coincide modulo \(I\). Relative to their average,
their \(e\)-coefficients are \(-t/(2r)\) and \(t/(2r)\), by the
mixed trace equation.

Write the \(B\) forms as \(z+a,z+b,w,m,n_0\), with \(a,b\) nonzero
and distinct. Normalize the two receiving forms by their left lengths,
so in their left and right reflected coordinates
\(z=X_1+\sigma Y_1,\ w=X_2-\sigma Y_2\). The nonreceiving pair
is normalized in the same way, with left axes at angle \(\vartheta\)
to the receiving axes and right-to-left signed ratios \(\rho,-\rho\).
Both \(\sigma\) and \(\rho\) are nonzero. Write \(Q_0,Q_\vartheta\)
for the trace-free quadratic codes of the two first axes. They are
independent because the \(B\) mixed span has dimension three.

Use target-plane vectors \(S,T\) for the two projected pair directions.
The full \(B\) readouts can be written
\[
 c_1S+i_1e,\quad c_2S+i_2e,\quad S-i e,\quad
 T+j e,\quad T-j e,\qquad
 c_1+c_2=1,\quad ac_1+bc_2=0,\quad i=i_1+i_2 .
\]
For the \(e\)-coefficients, the mixed trace-free equations force opposite
weights inside each pair after merging the split slot, because the
two pair directions are independent. The mixed trace equation is
\(\sigma i+\rho j=0\). Put \(\eta=ai_1+bi_2\). The nonzero doubled
pure output of \(A\) forces \(\eta\ne0\) by fundamental cancellation
in \(B\). In particular the duplicate readouts are independent in
\(S+I\), since their offset-weighted sum is \(\eta e\) and their
sum projects to \(S\).

Let \(f=f_L+f_R\) be the \(A\)-fundamental function from the
homogeneous \(B\) mixed-null combination with \(i=1,\ j=-\sigma/\rho\).
Its left and right codes are \(Q_0-(\sigma/\rho)Q_\vartheta\) and
\(\sigma^2 Q_0-\sigma\rho Q_\vartheta\). Their constant terms vanish
by equal lengths and opposite weights within each pair. Exactness
gives \(2dh+if=0\). In particular \(d=i=j=0\) if \(f\) is not
proportional to \(h\).

### Off-diagonal rank and the projected cross-null rank

On either input side of \(A\), the span of output-column and harmonic
simple tensors has dimension three. Its intersection with \(I\)
tensored with the input plane is the single line from the third
unit. On either side of \(B\), the projected simple tensors span
four dimensions, since the two vectors in each projected pair
are independent. The only relation is between the split slots,
whose full readouts give a nonzero \(I\)-tensor with the fixed
\(z\) side direction. The unprojected span on each side therefore
has dimension five. For each off-diagonal mixed block the two
groups give dimensions six and ten after tensoring with the other
input plane. Their intersection is the one-dimensional tensor on
\(I\) with the two fixed side directions just identified. The total
off-diagonal projection thus has rank \(30\).

Count the remaining directions in the parameter kernel of that
projection. The preceding scalar-channel calculations give 13 in
\(E_A/I\), 14 in the nonreceiving \(B\) channel, and 15 in the
constant channel. The first two counts omit the eight off-diagonal
directions from each calculation. For the last count the constant
unit gives nine additive functions and output derivatives give six
ranks detected in the two diagonal mixed blocks. All the directions
used here have zero full off-diagonal projection.

For the receiving channel put \(L_B=\{z=w=0\}\) in the formal \(B\)
harmonic coordinates. Its within-orbit input variations supply all
affine functions and the quadratics vanishing on \(L_B\). In the
13-dimensional same-orbit sector the remaining quotient consists
of two trace-free quadratic restrictions. The radial identities
restrict to the same radial line on \(L_B\). Output derivatives
already give \(F=f|_{L_B}\) in the quotient. In the receiving axes,
the right code restricts to its conjugate divided by \(\sigma^2\),
because the zero plane is the graph of a scaled reflection.
The separate left and right restrictions of \(f\) have codes
\[
 1-(\sigma/\rho)e^{2\mathrm i\vartheta},\qquad
 1-(\rho/\sigma)e^{-2\mathrm i\vartheta}.
\]
The second divided by the first is
\(-(\rho/\sigma)e^{-2\mathrm i\vartheta}\), which is nonreal.
Thus the two restrictions are independent and \(F\ne0\).

Take the opposite-input split-slot difference on the left in
direction \(h_L\), or on the right in direction \(h_R\).
The full off-diagonal residue is on \(I\), with the opposite side
fixed by \(z\). An opposite-side input change of the third \(A\)
unit cancels it, without altering the projected receiving channel.
This supplies the projections \(h_L,h_R\) in the full cross-null
kernel. With \(F\), they give both trace-free restrictions unless
all three restrictions lie on the line \(F\). Such a loss of one
rank cannot occur when \(f\) is proportional to \(h\), by the
independence of the separate restrictions of \(f\). Adding three
output directions detected by the \(A\) diagonal mixed block gives
16 receiving-channel ranks without loss and 15 with loss.
Consequently the full cross-null kernel has at least 58 projected
ranks modulo \(I\) without loss and 57 otherwise.

### Directions supported on \(I\) in the cross-null kernel

Let \(D\) be the scalar span of the nine squares, of dimension nine
by square independence. Output derivatives give its copy on \(I\).
The intersection of \(D\) with the scalar \(A\) sector (the constant,
\(A\) fundamentals, \(A\) doubles and \(A\) diagonal mixed products)
is
\[
 D_A=\operatorname{span}\{1,z,f,P^2,Q^2,(h+d)^2\}.
\]
Indeed, the difference of the split squares and the available
constant recover \(z\), and either split square then recovers \(z^2\).
The four homogeneous \(B\) squares have mixed rank three and their
mixed-null combination is \(f\). There are no additional directions
with zero \(B\) mixed projection.

The third \(A\) input derivatives give \(h+d\) times arbitrary
affine forms in the \(A\) coordinates. The first \(A\) pair gives
\(PQ\) on \(I\) by the input variations \(Q,-P\), whose quotient
cancels and whose \(e\)-coefficients differ. To count these directions
modulo \(D_A\), restrict quadratic parts to \(h=0\). In coordinates
\(X=x_\perp,\ Y=y_\perp,\ y=y_\parallel\) on this hyperplane,
\(x_\parallel=-t y\). The two radial forms restrict to
\(U=X^2+t^2y^2,\ V=Y^2+y^2\). The homogeneous representative of
\(z\) restricts, modulo \(P^2,Q^2,U,V\), to a nonzero multiple of
\(M=-t y^2-XY\). Indeed, the \(e\)-weighted homogeneous quadratic
of \(A\) is \(-t(P^2-Q^2)/(2r)+h^2\), with mixed part
\(t(x_\parallel y_\parallel-XY)\). Removing the mixed part leaves
the doubled terms canceled by the nonzero multiple \(2\eta z\),
up to the radial terms.

The six restricted forms \(P^2,Q^2,M,U,V,PQ\) are independent.
Set \(u=X+rY,\ v=X-rY,\ A_0=(r-t)c,\ B_0=-(r+t)s\), so that
\(P=A_0y-su,\ Q=B_0y+cv\) on \(h=0\). The linear test with
values
\[
 \mathcal L(y^2)=1,\quad\mathcal L(X^2)=-t^2,\quad
 \mathcal L(Y^2)=-1,\quad\mathcal L(XY)=-t,\quad
 \mathcal L(yX)=\mathcal L(yY)=0
\]
kills \(M,U,V\), which are independent. If \(A_0B_0\ne0\),
\(P^2,Q^2\) have independent \(yu,yv\) coefficients. Subtracting
\(B_0P^2/(2A_0)+A_0Q^2/(2B_0)\) from \(PQ\) removes them and
leaves test value \((A_0^2+B_0^2)^2/(2A_0B_0)\ne0\).
If \(A_0=0\), the \(yv\) coefficient of \(Q^2\) and the \(yu\)
coefficient of \(PQ\) are nonzero, and \(\mathcal L(P^2)=-B_0^2\).
If \(B_0=0\), use the \(yu\) coefficient of \(P^2\), the \(yv\)
coefficient of \(PQ\), and \(\mathcal L(Q^2)=-A_0^2\).
The two scalars cannot both vanish.

In the formal degree-two \(A\) polynomials the kernel of evaluation
is generated by the two radial squared-length identities minus
their constants. Independence of the six restrictions thus forces
any homogeneous product \(h\) times a linear form that lies in
the quadratic part of \(D_A\) to be a multiple of \(h^2\).
It follows that the affine inputs whose product with \(h+d\)
lies in \(D_A\) are generated by \(h+d\), and also by \(1\)
if \(f\) is proportional to \(h\). The third unit adds three
ranks if \(f\) is proportional to \(h\) and four otherwise.
The same restriction calculation gives one additional rank
for \(PQ\). In this span together with \(D_A\), the pure \(A\)
fundamental functions are precisely \(\operatorname{span}\{h,f\}\).
Indeed, cancellation of the quadratic parts first eliminates
\(PQ\) and all square terms other than the \(h^2\) term, leaving
linear residues along \(h,f\). Both are available, since the
third unit gives \(h+d\) and the constant is available.

At least one split slot has different \(I\)-to-\(S\) readout
ratio from the partner \(w\), because the duplicate readouts are
independent. Scale the variations \(w,-(z+a)\) in that slot and
partner by their projected readouts, or use \(b\) in place of \(a\).
They cancel in the receiving quotient and yield an \(I\) multiple
of \((z+a)w\) or \((z+b)w\). Its nonzero \(B\) mixed-skew
coordinate is independent of the earlier directions. The resulting
supported count is 14 if \(f\) is proportional to \(h\) and
15 otherwise. Its intersection with pure \(A\) fundamentals
remains exactly \(\operatorname{span}\{h,f\}\).

The rank counts are successive. Choose 30 directions independent
in the off-diagonal projection, then 58 or 57 cross-null
directions independent modulo \(I\), then 14 or 15 cross-null
directions supported on \(I\). This proves rank at least \(102\).
When \(f\) is not proportional to \(h\) and there is no projected
loss, the rank is at least \(103\). At rank \(102\), the counted
directions span the full Jacobian image. In particular a pure
\(A\)-fundamental function along \(I\) belongs to that image
exactly when its scalar function lies in \(\operatorname{span}\{h,f\}\).

### The normal quadratic argument at rank 102

Let \(F_{\rm res}\) be the residual vector on the grid and
\(J=DF_{\rm res}\). Suppose an analytic exact curve through a
rank-\(102\) point has tangent \(v\), and a smooth family of
parameter variations along the curve has \(J\)-image
\(\gamma(s)G_s\), with \(\gamma(0)=0,\ \gamma'(0)\ne0\), and
\(G_0\) outside the image at the point. Its value \(u\) at the
point is right-null. Choose a linear residual test \(L\) annihilating
the image with \(L(G_0)\ne0\). Differentiation gives
\(L D^2F_{\rm res}[v,u]\ne0\), since the derivative of the
variation contributes a term killed by \(LJ=0\). Along the exact
curve, \(v\) is right-null and \(L D^2F_{\rm res}[v,v]=0\).
The Hessian restriction on these two directions is indefinite
and nondegenerate.

Use 102 independent residual components as local coordinates.
In the remaining coordinates, the Morse lemma with parameters
makes the scalar residual test an indefinite two-variable
quadratic plus a function of the other coordinates. A strip
of width \(O(\sqrt{\varepsilon})\) for the quadratic has area
\(O(\sqrt{\varepsilon}\log(1/\varepsilon))\) on a bounded
neighborhood, uniformly in its additive shift. This follows in
product coordinates by integrating the interval lengths in one
variable. The 102 regular residual coordinates contribute
\(O(\varepsilon^{51})\), so \(\lambda\ge103/2\). At rank at
least 103, the regular coordinates alone give this bound.

### Closing the case \(f\) proportional to \(h\)

In the nonreceiving pair's reflected axes write
\(m=X'_1+\rho Y'_1,\ n_0=X'_2-\rho Y'_2\).
Use the input variations \(X'_1-\rho Y'_1,\ X'_2+\rho Y'_2\).
Their projected \(T\) component is the constant \(1-\rho^2\)
on the grid, removed by an output derivative of the constant
unit. The residual direction is \(j e\,G\), where
\[
 G=(X'_1)^2-(X'_2)^2-\rho^2\big((Y'_1)^2-(Y'_2)^2\big).
\]
This is pure \(A\)-fundamental, and its left code \(Q_\vartheta\)
is independent of the left code \(Q_0-(\sigma/\rho)Q_\vartheta\)
of \(f\). It lies outside \(\operatorname{span}\{h,f\}\).
If \(j\ne0\) it supplies rank 103.

If \(j=0\), vary \(i\) and \(j=-(\sigma/\rho)i\) along the
mixed-null weights, holding the harmonic parts and offsets \(a,b\)
fixed. Choose \(i_1,i_2\) to keep \(i_1+i_2=i\) and
\(ai_1+bi_2=\eta\). Choose the third \(A\) offset by \(2dh=-if\),
and compensate the constant term with the constant unit.
This is an analytic exact family, because the mixed, doubled
and fundamental coefficients satisfy the same cancellation
equations at every point. The previous variation has Jacobian
image \(j eG\) along the curve with \(j'\ne0\). At rank 102
the normal quadratic argument applies.

### Closing the projected-loss case with \(f\) not proportional to \(h\)

Now \(d=i=j=0\). The restrictions of \(h_L,h_R\) are nonzero
and along \(F\) in the trace-free quotient by the loss assumption.
Neither restriction of \(f_L,f_R\) is along \(F\), because they
are independent and sum to \(F\). In particular
\(h_L\notin\operatorname{span}\{h,f\}\). Comparing right
components in \(h_L=\alpha h+\beta f\) would otherwise
force \(\alpha=\beta=0\).

The split \(I\)-to-\(S\) ratios are \(M_0a,M_0b\), where
\(M_0=-\eta/(ab)\ne0\). Write \(g_1,g_2\) for input variations
scaled by their projected readouts, and put
\(H=g_1+g_2,\ K=ag_1+bg_2\). Their projected \(S\) output is
\(zH+K\), and their \(I\) component is
\[
 M_0(z+a+b)K+\eta H.
\]
Take \(H=0,\ K=h_L\) and cancel the off-diagonal mixed
projection by the third \(A\) input variation \(-M_0 z_R\),
where \(z=z_L+z_R\) is split by input side. The projected
receiving component is now \(h_L\), and the actual \(I\) component
is \(M_0(z_Lh_L-z_Rh_R+(a+b)h_L)\).

Cancel the receiving projection by subtracting a multiple of
\(f\) and using an available constant and within-orbit \(B\)
input variations. More precisely, after subtracting the \(f\)
term the homogeneous restriction to \(L_B\) is radial.
Subtract a radial squared-length form, constant on the grid,
so the restriction vanishes. The resulting form is
\(zH+wK'\) for homogeneous linear \(B\) forms \(H,K'\).
Realize \(zH\) by taking \(K=0\) in the duplicate variations,
and realize \(wK'\) through the partner, whose \(I\)-coefficient
is zero. The only \(I\) leakage from the correction is a
homogeneous \(B\) fundamental from \(\eta H\). This belongs
to the homogeneous \(A\) quadratic sector after evaluation.

At \(d=0\) the counted \(I\) directions contain that entire
quadratic sector including the constant. Indeed
\(1,z,P^2,Q^2,h^2\), the three further homogeneous products
of \(h\) with \(A\) harmonics, and \(PQ\) have rank nine by
the restriction calculation, and the evaluated sector has
dimension nine. We can therefore remove every term in this
sector and divide by \(M_0\), leaving a variation with image
\[
 e\big(P_*+(a+b)h_L\big),\qquad
 P_*=\text{the pure \(A\)-fundamental part of }z_Lh_L-z_Rh_R .
\]
If the residue lies outside \(\operatorname{span}\{h,f\}\),
it gives rank 103.

Otherwise vary \(a+b\) keeping \(a-b,\eta\) and all harmonics
fixed. Keep \(c_1=-b/(a-b),\ c_2=a/(a-b)\) and
\(i_1=-i_2=\eta/(a-b)\). The split group's quadratic and
fundamental coefficients remain fixed, and the constant unit
compensates the change in DC. Along this analytic exact family
the square span and the counted supported quadratic sector
are fixed. The corrections can be taken smoothly by continuing
independent columns representing these fixed spaces. Subtract
a smooth representative of the fixed base residue in
\(e\operatorname{span}\{h,f\}\), available from the third offset
derivative and the square span. The resulting variation has
image \((a+b-a(0)-b(0))e h_L\). Since \(eh_L\) is outside
the Jacobian image at rank 102, the normal quadratic argument
applies in this last case.

## Rank bound for a split pair of mixed rank four

Consider \((3,5,1)\) with \(I\) a line and a projected split pair
of \(B\) with offsets \(a,b\), both nonzero and \(a\ne b\).
Use the earlier notation \(z+a,z+b,w,m,n\). Suppose the four
effective \(B\) harmonic shapes \(z,w,m,n\) have mixed rank four.
Their mixed matrices are independent, so the full effective
readouts have zero \(I\) component: the only possible such
components would be coefficients of a mixed-null relation.
Consequently the \(B\) doubled terms vanish before projection.
The \(A\) fundamental is zero by exact cancellation, and all
three \(A\) offsets vanish because its harmonic rows are
independent and each readout is nonzero.

The two split readouts are independent. Their sum projects to
the receiving readout \(S\), while their offset-weighted sum
is nonzero on \(I\) because it cancels the \(A\) doubled output.
Thus the full \(B\) side spans have dimension five and their
projections along \(I\) have dimension four, as in the
mixed-rank-three split proof. The off-diagonal rank is 30.

In the off-diagonal kernel, first project along \(I\). The
\(A\) quotient contributes 14 ranks from its ten same-orbit
ranks and the four \(B\) mixed ranks. The nonreceiving \(B\)
channel contributes 14 from its nine pair ranks, the scalar
copies of \(z,z^2\), and three \(A\) mixed ranks. The constant
channel contributes 16 from its nine additive ranks and the
three and four mixed ranks of \(A\) and \(B\).

In the receiving channel the split readout scalars are nonzero
and \(a\ne b\). The two split input variations therefore give
\(zH+K\) for arbitrary affine \(B\) forms \(H,K\), by
independently prescribing the sum and offset-weighted sum of
the two variations. Together with the \(w\) input variations
this gives the 11-dimensional evaluated same-orbit span of
affine functions and homogeneous quadratics vanishing on
\(z=w=0\). The square of a nonreceiving form adds a nonradial
restriction on that plane. Its linear restriction is nonzero
because the four effective harmonic forms are independent.
The three \(A\) mixed ranks give a total of at least 15 in the
receiving channel.

On \(I\) itself, the square copies give nine ranks. Their
intersection with the scalar \(A\) sector is
\(\operatorname{span}\{1,z,P^2,Q^2,h^2\}\). Indeed the split
square difference gives \(z\) modulo constants, and there is no
mixed-null combination of the four effective homogeneous \(B\)
squares. The six-restriction calculation in the line split
proof gives four more ranks from the third \(A\) input
variations. Its kernel has dimension one since the square span
contains no pure \(A\) fundamental. The same calculation gives
the independent \(PQ\) direction from the principal pair.
This adds 14 supported ranks. Summing the successive counts
gives \(\operatorname{rank}J\ge30+14+14+16+15+14=103\), hence
\(\lambda\ge103/2\).

## Three offsets with mixed rank four in the five-unit line branch

Consider \((3,5,1)\) with \(I\) a line, all five projected \(B\)
readouts nonzero, and three nonzero \(B\) offsets. Assume the
\(B\) mixed rank is four. In this case \(\operatorname{rank}J\ge103\).

### The two projected channels

The three offset-bearing harmonic rows have rank two: their
projected fundamental relation gives dependence, and the full
harmonic rank is four with only two remaining rows. Their
projected readouts are on one line \(S\). Write their forms as
\(p_i+a_i\), \(i=1,2,3\), and their full readouts as
\(V_i=c_i S+k_i e\), where \(e\) spans \(I\) and all \(c_i,a_i\)
are nonzero. Write the remaining two homogeneous forms as
\(m,n\). In harmonic coordinates adapted to the offset-row
plane and these two remaining forms, the scalar clean
quadratic determinant is a nonzero constant times
\[
f(S)^2 f(\bar V_m)f(\bar V_n).
\]
The constant is nonzero because a generic scalar clean
quadratic has rank four. The determinant is the square of
\(\alpha(f)\beta(f)-u(f)^2-v(f)^2\). Unique factorization
therefore makes the two remaining weight forms proportional.
Their readouts lie on a common line \(T\) distinct from \(S\),
since the projected mixed target spans both dimensions.

The \(T\) channel is a clean pair. In each channel the harmonic
rows have rank two and both left and right projections have
rank two, by invertibility of its scalar mixed slice. Thus
the right coefficients are a linear function \(Mx_i\) of the
left coefficients in that channel. Its weighted left radial
block is a nonzero scalar identity, and the mixed slice is
that scalar times \(M^\top\). Therefore \(M\) is a nonzero
scaled reflection. The two maps are nonproportional because
the two mixed slices are independent. Their difference is a
nonzero trace-free symmetric matrix and is invertible, so the
two harmonic mean planes are complementary.

### Off-diagonal and projected ranks

In the \(S\) group, the relation with coefficients \(c_i a_i\)
among the \(x_i\) is nonzero in all three positions. Since
these vectors span a plane, their three projective directions
are distinct. The vector \((k_i)_i\) is not proportional to
\((c_i)_i\). If it were, mixed cancellation on \(I\) would
combine the mixed target matrix of \(S\) with the individual
mixed matrices of \(m,n\). The latter span contains the target
matrix of \(T\), but cannot contain both target matrices,
since it contains rank-one matrices. Thus both coefficients
at \(m,n\) and the proportionality coefficient at \(S\) would
be zero, contrary to \(\dim U_B=3\).

Any dependence among the three \(V_i\otimes x_i\) projects to
the unique relation with coefficients proportional to \(a_i\)
among the \(c_i x_i\). Its component on \(I\) would then force
\((k_i a_i)_i\) to be proportional to \((c_i a_i)_i\).
All \(a_i\ne0\), so this would make \(k\) proportional to \(c\).
The three tensors are therefore independent. The same proof
applies on the right, because the right coefficients are an
invertible linear image of the left coefficients within the
\(S\) group. In either side span the \(T\) pair adds two
independent quotient tensors. The full \(B\) side spans thus
have dimension five and their projections have dimension
four. The off-diagonal rank is 30.

To count the scalar \(S\) directions in the off-diagonal
kernel, let \(W\subset\mathbb R^3\) be the harmonic column space
of the three offset rows, with their diagonal form
\(\operatorname{diag}(c_i)\). Its restriction to \(W\) has
rank two. The nonzero offset vector \(a\) lies in the
one-dimensional, nondegenerate orthogonal complement of \(W\)
by the projected fundamental equation. Hence
\(\sum_i c_i a_i^2\ne0\). The three affine forms \(p_i+a_i\)
span the constants and the \(S\) mean plane: a homogeneous
relation must be proportional to \((c_i a_i)_i\), and its
constant term is nonzero for that relation.

The \(S\) input variations give all affine forms and the
quadratics vanishing on the common linear zero plane of the
\(S\) harmonic forms. This is the same evaluated span of
dimension 11 as in the mixed-rank-four split proof. A \(T\)
square adds a nonradial restriction on that plane, since the
mean planes are complementary. Three more ranks are detected
by the \(A\) mixed block, giving 15 in \(S\).

The \(T\) pair and the available constant give nine ranks.
Restricting the \(S\) squares to the \(T\) zero plane gives
linear parts \(2a_i p_i\) restricted to that plane. They span
two dimensions by complementarity and the nonzero offsets.
The \(T\) pair variations vanish on that plane, and the radial
identities and available constant have zero linear parts
there. This yields two additional ranks, followed by three
from the \(A\) mixed block, giving 14 in \(T\). The \(A\)
quotient contributes \(10+4=14\) and the constant channel
contributes \(9+3+4=16\).

### Supported ranks on \(I\)

The square copies give nine ranks on \(I\). The five \(B\)
squares have mixed rank four, so the scalar mixed kernel
is the single combination specified by their \(I\) weights.
Its nonconstant pure part on the grid is proportional to
\(z+\mu h\), with \(z\) the nonzero \(B\) fundamental function
that cancels the \(A\) doubled output and \(\mu\) a scalar.
The \(h\) term comes from cancellation with the \(A\)
fundamental. Thus the \(A\)-sector intersection of the square
span is generated by
\(1,z+\mu h,P^2,Q^2,(h+d_A)^2\). It contains no pure
\(A\) fundamental: the three \(A\) squares have independent
\(A\) mixed parts, and the remaining generator has nonzero
\(A\) doubled part.

The six-restriction calculation for the \(A\) triple applies
with this homogeneous doubled term \(z\), just as in the
rank-four case with a zero projected column. The third input
variations add four ranks, because a kernel multiplier can
only be a multiple of \(h+d_A\) plus a constant, and the
constant would require \(h\) in the square span. The principal
pair contributes the independent \(PQ\) direction. Thus the
supported rank is 14, and the total is at least
\(30+15+14+14+16+14=103\). This gives \(\lambda\ge103/2\).

## Rank bound when the split pair meets the whole triple output plane

Consider the other intersection in the $(3,5,1)$ occupancy, namely $I=E_A$, with all five $B$ readouts projecting nontrivially along $I$. The mixed rank of $B$ is three since $\dim U_B=4$. The offset analysis above gives exactly two offset-bearing $B$ units with proportional harmonic rows. Write them as $z+a,z+b$, with distinct nonzero $a,b$. Merging them in the quotient leaves clean pairs $z,w$ and $m,n_0$. In this branch $\operatorname{rank}J\ge103$.

The four effective $B$ harmonic shapes have mixed rank three. Therefore the $I$ components of their effective readouts are the coefficients of the unique mixed-null relation times one vector $v\in I$. The coefficients are opposite and nonzero within each pair. The scalar relation has a nonzero doubled term since the two left pair directions $Q_0,Q_\vartheta$ are independent. Let $u\in I$ be the offset-weighted sum of the actual split readouts. Each split readout's $I$ component belongs to $\operatorname{span}\{v,u\}$, as follows by solving for the two components using their sum and offset-weighted sum with $a\ne b$. The other $I$ components are multiples of $v$. Dependence of $v,u$ would give $\dim U_B\le3$, a contradiction.

The fundamental and doubled outputs of $B$ have lines $\mathbb Ru$ and $\mathbb Rv$, respectively. They cancel the doubled and fundamental outputs of $A$. Its third readout spans the doubled line and thus lies in $\mathbb Ru$. The three harmonic rows of the triple are independent and any two readouts are independent, as shown above. Consequently the triple's fundamental output on $\mathbb Rv$ forces exactly one offset-bearing $A$ unit. It cannot be the third. Swap the two principal slots if needed and write the triple forms as
$$
P+d,\qquad Q,\qquad h,\qquad
P=x_1+r y_1,\quad Q=x_2-r y_2,\quad h=c x_1+s x_2+t(c y_1+s y_2),
$$
with $d,r,t,c,s\ne0$ and $c^2+s^2=1$. The $B$ mixed-null doubled term $f$ is proportional to $P$, and the $B$ harmonic $z$ is proportional to the triple's doubled output on $\mathbb Ru$.

### Off-diagonal and quotient ranks

On either input side the triple's simple-tensor span has dimension three, as in the line proof. The projected $B$ span has dimension four. Its unique split relation lifts to a nonzero simple tensor on $\mathbb Ru$ with the corresponding factor of $z$, so the full $B$ span has dimension five. The intersection of the triple's side span with $\mathbb Ru$ tensored with the input plane is precisely the line from its third unit. Indeed, modulo $\mathbb Ru$ the first two readouts are nonzero on the same line and their harmonic vectors are independent. On either off-diagonal mixed block, the two orbits give dimensions six and ten with a one-dimensional intersection. Thus the full off-diagonal projection has rank 30.

In its kernel, project the output along $I$. The constant channel gives 15 ranks and the nonreceiving channel gives 14 by the split-pair counts above. Both use changes inside the respective orbits and output derivatives. In the receiving channel, the within-orbit changes give all affine polynomials and the quadratics vanishing on the common linear zero plane of $z,w$. Their evaluated span has dimension 11 in the 13-dimensional same-orbit sector. The mixed-null square combination $f$ gives a nonzero trace-free restriction on that plane by the two-code calculation above. Three further directions are detected in the diagonal mixed block of $A$. The receiving channel therefore gives at least 15 ranks in the full off-diagonal kernel. In total the quotient along $I$ gives at least $15+14+15=44$ ranks in that kernel.

### Directions supported on the intersection plane

The nine square tables give 18 ranks supported in $I$. In each scalar channel there, their intersection with the $A$ sector is
$$
D_A=\operatorname{span}\{1,z,P,P^2,Q^2,h^2\}.
$$
The split difference and the constant recover $z$, and the effective $B$ mixed-null relation gives $f$, which is proportional to $P$. The three $A$ squares then recover $P^2,Q^2,h^2$.

Use the first two $A$ readouts as a basis of $I$ and write the third as $(\gamma,\nu)$, with $\gamma,\nu\ne0$. The within-orbit input variations of the triple have components
$$
(P+d)L_1+\gamma h L_3,\qquad Q L_2+\nu h L_3,
$$
where $L_j$ are arbitrary affine forms in the $A$ harmonics. Suppose both components lie in $D_A$. Their linear parts force the constant terms of $L_2,L_3$ to vanish because $P,Q,h$ are independent and the only linear direction in $D_A$ is $P$. They also force the linear part of $L_1$ to be proportional to $P$. In the first component, the remaining condition on the quadratic part is that $h L_3$ is in $D_A$ modulo constants and the two radial identities. Restricting to $h=0$, the independence of $P^2,Q^2,z$ and the two radial forms in the line branch forces $L_3$ to be proportional to $h$. That independence uses the homogeneous triple and the doubled line, which have the same formulas here.

In the second component it remains to bound the dimension of linear forms $L$ with $QL$ in the span of $P^2,Q^2,h^2,z$ and the radial forms $\|x\|^2,\|y\|^2$. This span has dimension at most six. At least four independent restrictions survive on $Q=0$. Put $x_2=r y_2$ there. Then $P^2$, $x_1^2+r^2y_2^2$ and $y_1^2+y_2^2$ are independent. If $r+t\ne0$, the square $h^2$ has a nonzero $x_1y_2$ coefficient, giving the fourth restriction. If $r+t=0$, then $h^2=c^2(x_1-r y_1)^2$. The two squares $P^2,h^2$ span $x_1^2+r^2y_1^2$ and $x_1y_1$. The linear combinations of the two restricted radial forms with zero $y_2^2$ coefficient are multiples of $x_1^2-r^2y_1^2$. Thus the four restrictions are independent in this case as well. Multiplication by $Q$ is injective on linear forms, so at most two independent $L$ satisfy the quadratic condition.

The kernel modulo $D_A$ of the 15 triple variations has dimension at most five. The affine form $L_1$ has at most two degrees of freedom, $L_3$ has at most one, and $L_2$ has at most two. Thus these variations add at least ten ranks supported in $I$. Finally, a split-slot and partner input syzygy from the line proof gives a nonzero $I$ readout times $(z+a)w$ or $(z+b)w$. At least one split slot differs from the partner in its $I$ component per unit of projected readout, since the split offset-weighted sum in $I$ is nonzero and the projected offset-weighted sum is zero. This derivative has a nonzero skew coordinate in the $B$ mixed block. The nine squares and the within-orbit $A$ variations all have zero projection there. Summing gives $30+44+18+10+1=103$, so $\lambda\ge103/2$ in this plane split branch.

## Zero projected column in the five-unit line branch

Consider the \((3,5,1)\) case with \(I\) a line and with one of the
five \(B\) readouts projecting to zero modulo \(I\). The four
remaining units form two clean homogeneous pairs after projection.
The entire subcase with \(B\) mixed rank four has
\(\lambda\ge 103/2\). Some rank-three conditions are given below.

### Form of the fifth neuron and projected ranks

Use the \(A\) coordinates \(P,Q,h+d\) and \(I\)-basis \(e\) from
the split-pair line proof. Write the extra \(B\) form and readout
as \(p+b\) and \(\kappa e\), with \(p=p_L+p_R\) homogeneous and
\(\kappa\ne0\). Its fundamental \(2\kappa b p\) cancels the doubled
terms of \(A\). These are nonzero on each side. Indeed, in the
\(A\) axes adapted to \(P,Q\), write the third left axis at angle
\(\theta\), with \(\sin(2\theta)\ne0\). The left doubled code is
proportional to \(e^{2\mathrm i\theta}-t/r\), and the right code
is proportional to \(t^2 e^{2\mathrm i\theta}-rt\), with \(rt\ne0\).
Neither vanishes. Thus \(b\ne0\) and \(p_L,p_R\ne0\). In particular
the extra unit, like the four clean units, uses both input sides.

The mixed tensor of \(p\) lies in the span of the other four
mixed tensors, by the \(I\)-mixed cancellation and
\(\kappa\ne0\). Thus the full mixed rank \(r_B\) is the mixed rank
of the clean four. Call \(p\) a landing if its homogeneous form
belongs to one of the two clean pair mean planes. These planes
have zero intersection, since the difference between the two
nonproportional scaled reflections is invertible.

On each side the simple tensor span of \(B\) has dimension five.
Its projection has dimension four, two for each clean pair, and
the extra unit supplies the sole independent tensor on \(I\) with
its \(p\) side direction. The triple \(A\) has simple tensor rank
three on each side, with the corresponding single \(I\)-factor
from \(h\). The calculation of the off-diagonal blocks in the
split-pair line proof therefore applies and gives rank \(30\).

Within the kernel of this off-diagonal projection, project the
output modulo \(I\). The scalar channel of the \(A\) pair gives
\(10+r_B\) ranks from its own sector, the third square and the
\(B\) diagonal block. The constant channel gives \(12+r_B\) from
the nine additive directions and the two mixed blocks. In each
clean \(B\) channel, the homogeneous pair gives nine own-sector
directions, a square from the other pair gives one, and \(A\)'s
diagonal mixed block gives three. If \(p\) lies outside this
pair's mean plane, its restriction to the pair zero plane is
nonzero. Then the linear term \(2bp\) in the restriction of its
square survives, adding a rank independently of the preceding
homogeneous square and radial directions. There is at most one
landing. Consequently the projected count in the full cross-null
kernel is at least
\[
 55+\mathbf 1_{\{\text{no landing}\}}+2(r_B-3).
\]

### Supported directions when \(r_B=4\)

Let \(D\) denote the nine-dimensional square span. Its intersection
with the scalar \(A\) sector is generated by the constant, the
three \(A\) squares, and one combination of the \(B\) squares
killing the \(B\) mixed block. In fact the \(B\) mixed rank is four,
and the \(I\)-weighted exact combination of the five \(B\) squares
belongs to that one-dimensional kernel. Its nonconstant pure
terms on the grid are \(2\kappa b p-2dh\). Dividing and removing
the constant thus gives a generator \(p+\mu h\) for a scalar
\(\mu\).

The homogeneous degree-two representative of \(p\) on the \(A\)
orbit is a nonzero multiple of the doubled output of \(A\).
On \(h=0\), it is therefore equivalent modulo the two radial
forms and \(P^2,Q^2\) to a nonzero multiple of
\(M=-t y_\parallel^2-x_\perp y_\perp\), just as for the form
\(z\) in the split-pair proof. In particular its six-restriction
calculation applies here without change to the homogeneous parts.
The product \((h+d)\) with arbitrary affine \(A\) forms adds four
directions modulo \(D\). Indeed, restriction to \(h=0\) forces
any affine multiplier in its kernel to be a multiple of \(h+d\)
plus a constant. The constant multiplier can only belong to the
kernel if \(h\) lies in \(D\), which is impossible. The \(A\) mixed
rank is three on its three squares, and its remaining generator
\(p+\mu h\) has nonzero \(A\)-doubled part and no mixed part.
The \(A\)-pair rotation also gives the independent direction
\(PQ\) on \(I\). The pure \(A\) fundamental intersection of
these \(9+4+1=14\) directions is exactly \(\operatorname{span}\{h\}\).
This follows by canceling all their quadratic parts in the same
restriction calculation, leaving only a linear multiple of \(h\).

For a clean \(B\) pair with distinct \(I\)-coefficients, its two
radial input variations give an extra candidate supported on \(I\).
In its normalized reflected coordinates with ratio \(s_i\ne0\),
write its pair as \(X_1+s_iY_1,X_2-s_iY_2\) and take input
variations \(X_1-s_iY_1,X_2+s_iY_2\). The projected component and
the average \(I\)-component are constants on the grid, and can
be removed by output derivatives of the constant unit. The
residue is a nonzero multiple of the pure \(A\)-fundamental
\(G_i\) with left and right trace-free codes
\[
 G_i=(Q_i^L,\ -s_i^2 Q_i^R),
\]
where \(Q_i^L,Q_i^R\) are the normalized first-axis codes on
each side of the pair.

**No landing.** At least one clean pair has distinct \(I\)-coefficients.
To see this, decompose a \(2\times2\) mixed matrix into the
symmetric trace-free plane and its orthogonal complement
\(\operatorname{span}\{\mathrm{Id},J\}\), where \(J\) is the
quarter-turn. Each pair sum is in the target plane, each pair
difference is a nonzero direction in its complement, and a nonzero
rank-one matrix has nonzero complementary part. The two pair
difference directions are independent since the four mixed
matrices have rank four. Thus the rank-one mixed contribution of
\(p\) forces at least one nonzero difference of \(I\)-weights in
the clean pairs.

If both differences are nonzero, the two \(G_i\) are independent.
Proportionality would imply that the normalized first-axis codes
on each side were equal up to the same sign and that the ratios
had the same magnitude. The two pairs would then use the same
two matched projective axes on the two sides, even if the axes
were exchanged simultaneously. Their mixed span would have
dimension at most two. Thus at least one \(G_i\) lies outside
\(\operatorname{span}\{h\}\).

If exactly one difference is nonzero, use coordinates in which
its pair has ratio \(\sigma\) and its complementary mixed direction
is the identity. In these coordinates the complementary direction
of \(p_L p_R^\top\) is also the identity, so \(p_R=\tau p_L\).
Normalize \(p_L\) to unit length, absorbing its scale in the
output and offset of the extra unit. Let \(D_1\) be the difference
of the two \(I\)-weights in this pair. The mixed trace equation
is \(\sigma D_1+\kappa\tau=0\). If \(G_1\) were proportional
to \(h\), then the full \(B\) doubled output would be along
\(G_1\), since it cancels \(2dh\) and may include zero as a
special case. Its left code in units with the common factor
\(1/2\) suppressed is \(D_1 Q_0+\kappa Q_p\). Hence the normalized
code \(Q_p=AQ_0\) has \(A=\pm1\). The right code is
\(\sigma^2D_1Q_0+\kappa\tau^2 A Q_0\). The relation between
the two codes demanded by \(G_1\) gives
\[
 2\sigma^2D_1+\kappa A(\tau^2+\sigma^2)=0,\qquad
 A(\tau^2+\sigma^2)-2\sigma\tau=0.
\]
Thus \(\tau=A\sigma\), and \(p\) is proportional to the
corresponding clean slot, a landing. Therefore in the no-landing
case at least one available radial direction adds to the 14
supported ranks. Together with the off-diagonal and projected
cross-null counts, this gives \(30+58+15=103\).

**Landing at a slot.** Normalize \(p=z\), one member of its
receiving pair \(z,w\). The four clean mixed matrices are
independent, so the \(I\)-mixed cancellation forces the \(I\)
weights to cancel the \(p^2\) term exactly. Thus \(d=0\). The
14 supported directions already contain the full nine-dimensional
\(A\) homogeneous quadratic and constant sector, by the preceding
restriction calculation with \(d=0\).

The extra unit's own input variations \((z+b)g\) in \(I\),
with \(g\) homogeneous in the \(B\) coordinates, can therefore
be counted after removing \(bg\), which is an \(A\)-doubled
function. Modulo the constant and the four clean homogeneous
\(B\) squares, the space of the resulting \(zg\) contributes
three directions. For this count restrict to \(z=0\).
The five restricted forms \(w^2,m^2,n_0^2,\|X\|^2,\|Y\|^2\)
are independent. Indeed, further restriction to \(w=0\) forces
the coefficients of \(m^2,n_0^2\) in any relation to agree:
their linear forms restrict to orthogonal gradients of equal
nonzero norm, while both radial forms restrict along one radial
line. In the axes for \(z=X_1+\sigma Y_1\) and
\(w=X_2-\sigma Y_2\), write the other pair's reflected map as
\(\rho F_\omega\), where
\[
 F_\omega=\begin{pmatrix}
 \cos\omega&\sin\omega\\ \sin\omega&-\cos\omega
 \end{pmatrix},\qquad \sin\omega\ne0.
\]
The sum of its squares is \(\|X\|^2+\rho^2\|Y\|^2+
2\rho X^\top F_\omega Y\). On \(z=0\) the mixed term contains
\(2\rho\sin\omega\,Y_1w\), which cannot be supplied by \(w^2\)
and the radial forms. Both coefficients of the other pair
therefore vanish. The remaining three forms are independent.

The displayed restriction calculation leaves just \(z^2\) in
the intersection of \(z\) times all homogeneous linear forms
with the four-square span, modulo constants and the radial
identities. It gives the stated three directions. The additional
previous pure \(A\) fundamental direction \(h\) can absorb at
most one. Thus the slot landing has rank at least
\(30+57+14+2=103\).

**Landing in a mean plane away from both slots.** Use receiving
axes so \(z=X_1+\sigma Y_1,w=X_2-\sigma Y_2\), with \(\sigma>0\).
Normalize the left vector of \(p\) to unit length, of angle
\(\phi\), so its right vector is \(\sigma\) times the reflection
at angle \(-\phi\). The first clean slot of the other pair has
left and right angles \(\theta,\psi\) and amplitude ratio
\(\rho>0\). Its reflected map has angle parameter
\(\omega=\theta+\psi\), with \(\sin\omega\ne0\) by independence
of the target slices. The complementary mixed direction of
this pair has phase \(\delta=\theta-\psi\), with \(\sin\delta\ne0\)
by mixed rank four. In complex coordinates these phases follow
from the conformal and anticonformal parts of a mixed simple
tensor: for left and right complex coefficients \(x,y\),
the phases are those of \(x\bar y\) and \(xy\), respectively.

Write \(e^{2\mathrm i\phi}=a_*+b_* e^{\mathrm i\delta}\) with real
\(a_*,b_*\). The non-axis assumption gives \(b_*\ne0\). Mixed
cancellation forces the two differences of clean \(I\)-weights to
be \(-\kappa a_*\) and \(-\kappa(\sigma/\rho)b_*\). In particular
the second is nonzero. Put \(q=\sigma/\rho>0\).
The two \(B\) doubled codes, in the convention suppressing the
common factor \(1/2\), are
\[
 \kappa b_* e^{\mathrm i\delta}(1-q e^{\mathrm i\omega}),
 \qquad
 \kappa b_*\sigma^2 e^{-\mathrm i\delta}
            (1-q^{-1}e^{\mathrm i\omega}).
\]
For example, the left code before the first weight cancels its
\(a_*\)-term is
\(-\kappa a_*-\kappa q b_*e^{2\mathrm i\theta}
 +\kappa e^{2\mathrm i\phi}\). The right formula follows from
the conjugate code of \(p\) and the right angle \(\psi\).
This doubled vector is nonzero and proportional to \(h\).

If both weight differences are nonzero, the two radial vectors
\(G_1,G_2\) add two new supported directions. To verify their
independence modulo \(h\), suppose the doubled vector were a
linear combination of \(G_1,G_2\). Divide by \(\kappa b_*\),
conjugate the left code and add it to the right code divided
by \(\sigma^2\). This eliminates the \(G_1\) coefficient.
After dividing by the common phase \(e^{-\mathrm i\delta}\)
the resulting equation has the form
\[
 2-q e^{-\mathrm i\omega}-q^{-1}e^{\mathrm i\omega}
 =v(e^{-\mathrm i\omega}-q^{-2}e^{\mathrm i\omega}),
 \qquad v\in\mathbb R .
\]
Comparing imaginary parts gives \(v=-q(q^2-1)/(q^2+1)\).
The real parts then give \(2=4q\cos\omega/(1+q^2)\), impossible
because \(q>0\) and \(\sin\omega\ne0\). Therefore \(h,G_1,G_2\)
are independent. This gives rank at least \(30+57+14+2=103\).

It remains to consider equal full \(I\)-weights in the landing
pair. Its two readouts then coincide at a vector \(C=S+ke\).
The other pair supplies \(G_2\), independent of \(h\) by the
same doubled-code calculation, so the rank is at least 102.
If it is exactly 102, we construct a normal Hessian.

Write \(p=u^\top(z,w)\). Add \(\beta C\) to the extra readout.
Replace the two preactivations of the receiving pair by affine
forms in \(z,w\) whose squares sum to
\[
 z^2+w^2-\beta(p+b)^2+\text{constant}.
\]
For small \(\beta\) the quadratic matrix \(\mathrm{Id}-\beta uu^\top\)
is positive definite and analytic square root and completion
of the square give these forms, reducing to \(z,w\) at
\(\beta=0\). Since the pair has a common full readout, this exactly
cancels the added extra term up to a constant. The constant unit
removes that change. This gives an analytic exact family.

Choose a homogeneous \(B\) harmonic \(g\) outside the receiving
mean plane. The extra unit input derivative \((p+b)g\) initially
lies in the cross-null output supported on \(I\). At rank 102
the 15 counted supporting directions span this part of the
image. They use only output derivatives into \(I\), \(A\) input
derivatives, and the other pair's radial direction. Correct
the extra input variation by a linear combination of these
parameter directions to make it right-null at the base point.
Continue the correcting representatives along the exact curve.
Their receiving \(S\) projection remains zero, since the
other pair and \(A\) stay fixed and the output copies into
\(I\) can be held there. The derivative of the Jacobian image
in the \(S\) channel is therefore \((p+b)g\).

For this comparison choose the receiving scalar functional \(S\)
to vanish on the full readout of the constant neuron. This is
possible because that readout has a nonzero constant component.
The derivative is outside the Jacobian image at the base
point. Its \(S\) component has zero off-diagonal and
\(A\) mixed projections. In that sector the only \(S\)-channel
\(B\) fundamentals in the base image are from the receiving
mean plane. The homogeneous receiving input derivatives
contribute that plane through their offsets. Their opposite
input perturbations have independent off-diagonal projections
and cannot contribute when those projections vanish. Output
derivatives from the three \(A\) squares have independent
\(A\) mixed projections, and the remaining square derivatives
have only the \(B\) fundamental \(p\) from the extra square.
Thus the \(B\) fundamental \(bg\) of \((p+b)g\) cannot occur.
A left-null test detects the derivative; differentiating along
the exact curve gives the same nonzero mixed normal Hessian
as in the split-pair proof. Together with rank 102 it yields
\(\lambda\ge103/2\).

### Remaining rank-three cases

At \(r_B=3\), the clean and extra mixed matrices can all be
made symmetric by one common right rotation. In these axes
the clean pairs have signed ratios \(\sigma,-\sigma\) and
\(\rho,-\rho\) along their axes. The normalized extra form
has left direction \(\phi\) and signed right ratio \(\tau\).
A mean-plane landing is then necessarily a slot landing,
since membership in a pair mean plane makes its left
direction an eigenvector of that pair's reflection.

Write \(Q_\phi=A_*Q_0+B_*Q_\vartheta\) for its unit doubled code,
and let \(D_1,D_2\) be the two differences of clean \(I\)-weights.
The mixed trace equation is
\(\sigma D_1+\rho D_2+\kappa\tau=0\).
The doubled coefficients on the basis \(Q_0,Q_\vartheta\)
on both sides, suppressing the same factor \(1/2\), are
\[
 D=(D_1+\kappa A_*,D_2+\kappa B_*;\
       \sigma^2D_1+\kappa\tau^2 A_*,\
       \rho^2D_2+\kappa\tau^2 B_*).
\]
The clean mixed-null doubled function \(f\) has codes proportional
to \((1,-\sigma/\rho;\sigma^2,-\sigma\rho)\).
If \(D\) belongs to this line, comparing right coefficients to
the corresponding left coefficients gives
\[
 (\tau^2-\sigma^2)A_*=(\tau^2-\rho^2)B_*=0,\qquad
 \tau=\sigma A_*+\rho B_*.
\]
The last identity uses the mixed trace and cancellation of the
\(f\) coefficients in it. If \(A_*B_*\ne0\), all three ratios
have the same magnitude, so \(A_*\pm B_*=\pm1\), with signs
set by the ratios. But the unit-code identity
\(1=A_*^2+B_*^2+2A_*B_*\cos(2\vartheta)\) precludes this,
since the pair codes are independent. If exactly one
coefficient is nonzero, its value is \(1\) or \(-1\) and
the ratio identity puts the extra form in the corresponding
slot. Thus away from a landing, \(d\ne0\) and \(f\) is not
proportional to \(h\).

In this rank-three nonlanding case the \(A\) intersection of
the square span has the same generators as for rank four,
with the additional \(f\). The quadric restriction calculation
therefore again gives four independent third-input directions
and one \(PQ\) direction, and the pure \(A\)-fundamental
intersection is now \(\operatorname{span}\{h,f\}\).
An extra-unit input change gives an independent skew coordinate
in the \(B\) mixed block. This supplies \(30+56+15=101\)
before the pair radial directions. In particular the same rank
method proves rank 103 if both \(D_1,D_2\ne0\) and
\[
 \mathcal M(D)
 =\kappa\left[A_*\left(\sigma+\frac{\tau^2}{\sigma}\right)
            +B_*\left(\rho+\frac{\tau^2}{\rho}\right)-2\tau\right]\ne0.
\]
Here \(\mathcal M\) is the linear functional on a doubled-code
vector \((l_1,l_2;r_1,r_2)\) given by
\(\sigma(l_1+r_1/\sigma^2)+\rho(l_2+r_2/\rho^2)\).
It annihilates \(f,G_1,G_2\). The displayed evaluation uses
the mixed trace relation. Since \(D\) is proportional to \(h\)
and the two radial directions are independent modulo \(f\),
they then add two ranks.

### Closing the rank-three nonlanding branch

Retain the notation of the preceding calculation. In particular
\(d\ne0\) and \(h,f\) are independent throughout this branch.
The first 101 ranks consist of 30 off-diagonal ranks, 56
cross-null ranks after projection along \(I\), and 15
cross-null ranks supported on \(I\). The intersection of the
subspace counted so far with the pure \(A\) fundamentals on
\(I\) is exactly \(e\operatorname{span}\{h,f\}\). The extra
direction used in the 15 supported ranks has a detected \(B\)
mixed-skew coefficient. It cannot enlarge that pure
intersection. Both weight differences cannot vanish,
because the mixed trace equation would then give
\(\kappa\tau=0\), whereas the extra unit is bilateral and
\(\kappa\ne0\).

Suppose first that \(D_1\ne0\). In the axes of the first clean
pair, write
\[
F_0=\begin{pmatrix}1&0\\0&-1\end{pmatrix},\qquad
F_\vartheta=\begin{pmatrix}C&S\\S&-C\end{pmatrix},\qquad
C=\cos(2\vartheta),\quad S=\sin(2\vartheta)\ne0.
\]
Thus \((z,w)=X+\sigma F_0Y\). The vector of the other pair's
two forms is an orthogonal change of coordinates of
\(X+\rho F_\vartheta Y\). Put
\(\Delta=\sigma^2+\rho^2-2\sigma\rho C>0\). The identity
\[
m^2+n^2-\Delta\|Y\|^2
=z\bigl[z+2((\rho F_\vartheta-\sigma F_0)Y)_1\bigr]
 +w\bigl[w+2((\rho F_\vartheta-\sigma F_0)Y)_2\bigr]
\]
follows by expanding the squared norm, since
\((\rho F_\vartheta-\sigma F_0)^\top
(\rho F_\vartheta-\sigma F_0)=\Delta\operatorname{Id}_2\).
Use the two expressions in brackets as input variations in
the first pair. Their sum with the common projected readout
can be removed using the square and constant readout
directions. Subtracting the average \(I\)-readout contribution
the same way leaves, up to a nonzero factor \(D_1/2\),
the following expression supported on \(I\):
\[
K_1=Q_0(X)+(2\sigma\rho Q_\vartheta-\sigma^2Q_0)(Y)
       +2\rho X^\top F_0F_\vartheta Y.
\]
Here \(Q_0,Q_\vartheta\) denote the quadratic forms of
\(F_0,F_\vartheta\). Subtract \((\rho C/\sigma)(z^2-w^2)\)
using the square copies on \(I\), and add
\((2\rho S/\sigma)zw\) using the supported pair rotation.
These changes cancel the scalar and skew parts of the mixed
matrix. The resulting pure doubled code, in the same
convention as \(D\), is
\[
K_1'=(1-2\rho C/\sigma,\ \rho/\sigma;\
              -\sigma^2,\ \sigma\rho),\qquad
\mathcal M(K_1')=\Delta/\sigma\ne0.
\]

If both weight differences are nonzero, the two radial
directions \(G_1,G_2\) are available. The three vectors
\(f,G_1,G_2\) are independent and span \(\ker\mathcal M\) in
the four-dimensional pure space. Adding \(K_1'\) spans that
space, and therefore gives at least two ranks after
quotienting by \(h,f\). The Jacobian has rank at least 103.

For a single nonzero weight difference, exchange the two
pairs if necessary to take \(D_1\ne0,\ D_2=0\). Write
\(q=\rho/\sigma\), \(u=\tau/\sigma\) in this calculation.
Normalize the right code coordinates by \(\sigma^2\). Then
\[
f=(1,-1/q;1,-q),\quad G_1=(1,0;-1,0),\quad
K_1'=(1-2qC,q;-1,q)
\]
up to separate nonzero scalar factors. These three vectors
are independent by the nonzero \(\mathcal M\)-value of
\(K_1'\) and the independence of \(f,G_1\).
Since \(D_1=-\kappa u\), the image of \(D/\kappa\) modulo
\(G_1\), in the coordinates \((l_1+r_1,l_2,r_2)\), is
\[
\bigl((1+u^2)A_*-2u,\ B_*,\ u^2 B_*\bigr).
\]
A nonzero annihilating row for \(f,G_1,K_1'\) in those
three coordinates is
\((1-q^2,\ 2q(1-qC),\ 2(C-q))\).
Let \(P_\phi=\cos(2\phi)\), \(U_\phi=\sin(2\phi)\).
Using \(A_*=P_\phi-CU_\phi/S\) and \(B_*=U_\phi/S\), this row
evaluated on \(D/\kappa\) gives
\[
\begin{aligned}
F(q)&=(1-q^2)X_*+Y_*\bigl[2q-(1+q^2)C\bigr],\\
X_*&=(1+u^2)P_\phi-2u,\qquad
Y_*=(1-u^2)U_\phi/S .
\end{aligned}
\]
If \(F(q)\ne0\), the two available directions \(G_1,K_1'\)
add two ranks modulo \(h,f\). At a zero of \(F\), they
still add at least one rank, since \(f,G_1,K_1'\) are
independent and \(h\) is independent of \(f\). Thus the
Jacobian rank is at least 102 at every such point.

Every zero of \(F\) is simple. Its discriminant as a
polynomial in \(q\) is \(4(X_*^2+S^2Y_*^2)\). If both
\(X_*,Y_*\) were zero, then \(|u|=1\) or \(U_\phi=0\).
The equation \(X_*=0\) in either case forces
\(U_\phi=0\) and \(u=P_\phi=\pm1\), which puts \(p\) on
one of the first pair's slots. Nonlanding excludes this.
The discriminant also handles a linear \(F\), whose
remaining slope is then nonzero.

It remains to handle rank exactly 102 at a zero of \(F\).
Vary \(\rho\) locally with the second pair's axes fixed,
and scale its common full readout by \(\rho(0)/\rho\).
Its two full readouts coincide because \(D_2=0\). Their
equal weights cancel both doubled terms, and the rescaling
preserves the pair's full mixed tensor, including its
\(I\) component. Only a constant term changes, which the
constant unit can absorb. Thus this gives an analytic
exact curve, with \(D,h,G_1\) fixed and \(q\) varying
with nonzero derivative. The square combination \(f\)
and the corrected \(K_1'\) depend smoothly on \(q\).

At the base point choose \(X_0\) to be one of the two
available images \(G_1,K_1'\) that is independent modulo
\(h,f\), and denote the other by \(Y_0\). The full
rank-102 image intersects the pure \(A\)-fundamental
functions on \(I\) exactly in \(e\operatorname{span}
\{h,f,X_0\}\), by the successive rank counts. Continue
their pure supported representatives as \(X(q),Y(q)\).
The determinant of \(h,f(q),X(q),Y(q)\) is \(F(q)\)
times a nonvanishing smooth factor, since the displayed
annihilating row is nonzero and represents the same
three-vector annihilator. Subtract from the representative
of \(Y(q)\) the fixed linear combination of the smooth
representatives of \(h,f(q),X(q)\) that cancels its image
at the base point. Wedging the corrected image with
\(h,f(q),X(q)\) is unaffected by that subtraction. Because
the base image is zero and \(F\) has a simple zero, its
derivative lies outside the base pure intersection and
therefore outside the full image. The normal quadratic
argument gives \(\lambda\ge103/2\). This completes the
nonlanding case.

### Coverage of the \((3,5,1)\) occupancy

With a line intersection and all five projected \(B\) readouts
nonzero, the clean fundamental equations place the offset-bearing
readouts on one line. They force two or three nonzero offsets:
one cannot cancel, and four or more would leave at most one term
in a scalar channel annihilating that line. Two offsets give
the split-pair branches proved above. Three offsets are excluded
at mixed rank three by the paired obstruction and treated at
mixed rank four by the three-offset rank bound.

With a line intersection and a zero projected \(B\) column,
the mixed-rank-four and all mixed-rank-three nonlanding cases
are proved above. At mixed rank three, the
[\(f\parallel h\) slot landings](#a-rank-three-slot-landing-in-the-five-unit-line-branch)
also satisfy the strict bound. The other slot landings remain
open. For plane intersection,
the split-pair proof covers five nonzero projected columns, and
the [slot landing](#a-zero-projected-readout-on-a-clean-slot-in-the-five-unit-plane-branch)
and [nonlanding](#a-nonlanding-zero-projected-readout-in-the-five-unit-plane-branch)
proofs cover a zero projected column.

## Excluding a rank-two constant channel in the six-unit orbit

In the \((3,6,0)\) occupancy, quotient the \(B\) output along \(E_A\).
The projected output span has dimension three and contains the
two-dimensional mixed target plane \(E_B\). Let \(f_0\) annihilate
\(E_B\) in that quotient. Its two scalar radial quadratic terms
either both vanish or both are nonzero.

Suppose that only the left radial term is nonzero, exchanging the
two input sides if necessary. On the support of
\(\nu_j=f_0(\bar V_j)\), of size \(m\), let \(D=\operatorname{diag}(\nu)\).
Let \(X,Y\) be the supported left and right harmonic row matrices,
and let \(d\) be the supported offsets. The clean scalar equations are
\[
X^\top DX=\alpha\operatorname{Id}_2,\quad \alpha\ne0,\qquad
Y^\top DY=0,\qquad X^\top DY=0,\qquad
X^\top Dd=Y^\top Dd=0 .
\]
Thus \(\operatorname{im}X\) is a definite two-plane, and
\(\operatorname{im}Y\) is totally isotropic in its nondegenerate
orthogonal complement. In particular \(m\ge2\) and
\(\operatorname{rank}Y\le\lfloor(m-2)/2\rfloor\).

We use two observations about the clean projected equations.

First, three harmonic forms cannot realize the full mixed target
with their right doubled output zero. Their three mixed rank-one
matrices would have to be independent, since the two-dimensional
mixed target has no nonzero rank-one matrix. The annihilator of their
three-dimensional mixed span is a nonzero combination of the
identity and the quarter-turn, and is therefore invertible. A shared
right direction would then imply a shared left direction and
proportional mixed matrices, contradicting independence. The three
right projective directions are thus distinct. Their three
trace-free doubled codes span two dimensions, since collinear
doubled codes come from at most two orthogonal projective directions.
The two doubled-code rows cannot both lie in the one-dimensional
kernel of the three-column output map realizing \(E_B\).

Second, the full \(B\) offset column cannot be a right harmonic
column combination. If \(d_j=y_j^\top b\) for all six rows, then
\(b\ne0\), since some \(B\) offset is needed to cancel the nonzero
doubled output of \(A\). The left fundamental output of \(B\) in the
quotient would be twice the contraction of the mixed target with
\(b\) on the right. This contraction has rank two for every nonzero
\(b\), whereas the clean quotient has zero fundamental output.

These observations exclude every possible support size.

- For \(m=3\), the supported right vectors vanish. The remaining
  three units must give the full mixed target and zero right
  doubled output, which the first observation excludes.
- For \(m=5\), the supported right vectors span at most a line.
  Contracting the mixed target on the right by a nonzero vector
  perpendicular to that span would leave at most one term, which
  cannot give rank two.
- For \(m=6\), the supported right span has rank two because the
  mixed target uses the full right plane. Its column space is a
  maximal totally isotropic plane in the four-dimensional
  complement of \(\operatorname{im}X\). The clean fundamental
  equations therefore give \(d\in\operatorname{im}Y\), contrary to
  the second observation.
- For \(m=4\), the supported right vectors span a line \(R\) in the
  right harmonic plane. If they all vanished, the remaining two
  rank-one mixed matrices could not span the full target plane.
  Contracting the mixed target in \(R^\perp\) forces both omitted
  right vectors to have nonzero \(R^\perp\) component and the two
  omitted projected readouts to be independent. The supported
  right doubled codes lie on the code line \(Q(R)\). Project the
  right doubled equation perpendicular to \(Q(R)\). By independence
  of the omitted readouts, each omitted doubled code lies on
  \(Q(R)\). Its right vector therefore lies in \(R\) or \(R^\perp\).
  The perpendicular contraction forces \(R^\perp\) for both.
  Applying the same contraction to the right fundamental equation
  now gives zero offsets in both omitted rows. On the support,
  the column space of \(Y\) is a maximal totally isotropic line in
  the nondegenerate two-dimensional complement of
  \(\operatorname{im}X\). Hence the supported \(d\) belongs to that
  line. Because the omitted right vectors are perpendicular to
  \(R\) and their offsets are zero, the full offset column is a
  right harmonic column combination. This contradicts the second
  observation.
- For \(m=2\), the supported right vectors and offsets are zero by
  the displayed equations. The remaining four projected readouts
  lie in \(E_B\), with the full mixed target and zero right doubled
  and fundamental output. Each of the four projected readouts is
  nonzero, since otherwise the first observation applies. The
  four harmonic rows have rank at least three. Otherwise their
  left coefficients have the form \(x_j=M y_j\) for one map \(M\),
  because the right projection has rank two. The right-clean
  scalar quadratic blocks would then make every mixed slice a
  scalar multiple of \(M\). Rank four would force all four offsets
  to vanish by the fundamental equation and the nonzero readouts.
  At rank three the kernel of the transposed harmonic matrix is
  one-dimensional. The fundamental equation forces all
  offset-bearing projected readouts onto a line in \(E_B\).
  There are at least two such offsets, since a single nonzero
  offset on a nonzero harmonic row cannot cancel. There are at
  most two, since a nonzero functional on \(E_B\) killing their
  readout line must retain at least two other rows to realize
  a rank-two mixed slice. The two offset-bearing harmonic rows
  are proportional by their projected fundamental equation.
  Merging them in the homogeneous quadratic terms leaves at
  most three effective units with full mixed target and zero
  right doubled output, again excluded by the first observation.

## Excluding a rank-four constant channel in the six-unit orbit

Continue with the same \((3,6,0)\) quotient, and suppose both scalar
radial terms of \(f_0\) are nonzero. For a general functional \(f\)
on the three-dimensional projected output, write the radial
coefficients as \(\alpha(f),\beta(f)\), and the trace-free mixed
matrix as \(\left(\begin{smallmatrix}u&v\\v&-u\end{smallmatrix}\right)\).
The scalar quadratic determinant is \(Q(f)^2\), where
\[
Q=\alpha\beta-u^2-v^2=s^2-t^2-u^2-v^2,\qquad
s=(\alpha+\beta)/2,\quad t=(\alpha-\beta)/2.
\]
The map \(f\mapsto(s,t,u,v)\) is injective, since the common kernel
of \(u,v\) is the line of \(f_0\), on which the radial coefficients
are nonzero. Therefore \(Q\) cannot vanish identically on a
two-dimensional subspace of the projected output dual. Such a
subspace contains a nonzero \(f\) with \(s(f)=0\), at which
\(Q(f)<0\).

We also use [the clean five-unit constant-channel
restriction](FOUR-FIVE-OUTPUT-STRUCTURE.md#clean-five-unit-blocks).
At most five harmonic rows with the full mixed plane, clean
doubled terms, three-dimensional projected output span, and a
nonzero radial term on the mixed annihilator require a constant
unit. The restriction concerns homogeneous quadratic terms, so it
also applies after merging proportional harmonic rows for those
terms. Merging retains a nonzero homogeneous form whenever the
merged readout is nonzero.

Every projected readout is nonzero: a zero projected column could
be discarded, giving just such a block with at most five
nonconstant units. Write \(H\) for the support of \(f_0(\bar V_j)\).
The \(f_0\) scalar quadratic form has rank four, so
\(|H|\ge4\). If \(|H|=4\), the four supported harmonic rows are
independent, and the \(f_0\) fundamental equation gives zero
offsets on \(H\). The other two offsets must both be nonzero, since
the \(B\) fundamental in the full output is nonzero and one term
with nonzero projected readout cannot cancel in the quotient.
The projected fundamental equation then makes their two harmonic
rows proportional. Merging them gives a block of at most five
nonconstant units, contrary to the same restriction. Therefore
\(|H|\) is five or six.

Let \(D\) be the support of the \(B\) offsets, and let \(B_D\) be the
span of their projected readouts. At least two offset-bearing rows
belong to \(H\). With only one, the \(f_0\) fundamental equation
could not vanish. With none, at most one offset could be nonzero,
and its nonzero projected readout would prevent cancellation. The
earlier offset bound gives \(|D|\le4\).

- If \(|D|=2\), the \(f_0\) fundamental equation makes the two
  supported harmonic rows proportional. Their merger again leaves
  at most five nonconstant units.
- Suppose \(|D|=3\) and all its rows are in \(H\). The \(f_0\)
  fundamental equation forces \(\operatorname{rank}Z_D\le2\).
  Rank one allows a merger into a block of at most four harmonic
  rows. At rank two, the projected fundamental equations give
  \(\dim B_D=1\). Its line is outside \(E_B=\ker f_0\), so
  projection along that line preserves the two-dimensional mixed
  plane and drops all three offset-bearing units. The surviving
  three cannot form a clean doubled block with that mixed plane.
- Suppose \(|D|=3\) with just two rows in \(H\). Those two harmonic
  rows are proportional by the \(f_0\) equation. If the third row
  were independent of them, the projected fundamental equation
  would force its projected readout to vanish. Hence all three
  rows are proportional, and merging them leaves at most four.

It follows that \(|D|=4\). Since the full harmonic rank is four
and only two rows are outside \(D\), \(\operatorname{rank}Z_D\ge2\).
The projected fundamental equations give
\(\dim B_D+\operatorname{rank}Z_D\le4\). If \(\dim B_D=1\), its
line is outside \(E_B\) because \(D\) meets \(H\). Projecting it
away would retain the full mixed plane on just two rows, which is
impossible. Thus \(\dim B_D=2\) and \(\operatorname{rank}Z_D=2\).

Finally fix either zero-offset unit \(j\). Its projected readout
is nonzero, so \(f(\bar V_j)=0\) defines a two-dimensional subspace
of the projected output dual. Throughout that subspace the
surviving harmonic rows lie in the rank-two offset span plus the
single other zero-offset row. The scalar quadratic form has rank
at most three, and \(Q(f)=0\) throughout the subspace. This
contradicts the property of \(Q\) proved above.

Together with the rank-two exclusion, this forces both constant
radial terms to vanish in every \((3,6,0)\) exact fit.

## A six-unit branch with a constant generated by three offsets

Consider the \((3,6,0)\) occupancy with \(I\) a line, and call the
three-unit and six-unit orbits \(A\) and \(B\). The clean quotient of
the \(B\) output along \(I\) has dimension three and contains the
two-dimensional mixed target plane. Let \(f_0\) be a nonzero quotient
functional annihilating that plane. This section assumes both scalar
radial terms in the \(f_0\) channel vanish. Then \(f_0\) has support
exactly three on the six \(B\) readouts, and \(\lambda\ge103/2\).

### Structure of the projected six-unit block

Write \(D=\operatorname{diag}(\nu)\) on the support of the weights
\(\nu_j=f_0(\bar V_j)\), and restrict the harmonic rows \(Z\) and offsets
\(d\) to that support. The clean equations give
\[
Z^\top D Z=0,\qquad Z^\top D d=0,\qquad d^\top Dd\ne0 .
\]
The last inequality follows from the nonzero target constant in this
channel. On a support of size \(m\), the column space of the restricted
\(Z\) is totally isotropic in \(d^{\perp_D}\), a nondegenerate space of
dimension \(m-1\). Its rank is therefore at most
\(\lfloor(m-1)/2\rfloor\). The full six-row harmonic matrix has rank four,
so the restricted rank is at least \(m-2\), which gives \(m\le3\).
The target constant makes the support nonempty, and every supported
unit has a nonzero harmonic row. The restricted rank is therefore
at least one. Its upper bound \(\lfloor(m-1)/2\rfloor\) gives \(m\ge3\),
so \(m=3\) and the restricted rank is one.

Rescale the three supported rows to the same homogeneous form \(z\).
Denote their offsets by \(a_1,a_2,a_3\) and
their full readouts by \(V_1,V_2,V_3\). The equations in \(f_0\) give
\(\sum_i\nu_i=\sum_i\nu_i a_i=0\) and
\(\sum_i\nu_i a_i^2\ne0\). Thus the three offsets are distinct. In
particular the three square tables span \(1,z,z^2\).

In the clean three-dimensional quotient, project further onto its
mixed target plane along an independent direction and merge the
three copies of \(z\) in the homogeneous quadratic terms. This gives
four harmonic rows with the full two-dimensional mixed target and
clean doubled terms. They form two clean pairs by the four-unit lemma.
Write the pairs as \(z,w\) and \(m,n\), with normalized projected
readouts \(S\) and \(T\), respectively. The four harmonic forms are
independent. The other three units have \(f_0\) weight zero, so their
full projections to the clean three-dimensional quotient are the same
as their readouts in this two-dimensional plane. The clean fundamental
equation in the three-dimensional quotient now gives zero offsets at
\(w,m,n\) and \(\sum_i a_i\bar V_i=0\).

Write \(e\) for a basis of \(I\), \(W\) for the full readout of \(w\), and
\(\widehat S=\sum_i V_i\). The sum has clean quotient readout \(S\),
since \(\sum_i\nu_i=0\). Exactness of the fundamental cancellation gives
\(\sum_i a_i V_i=\eta e\) with \(\eta\ne0\), since the doubled output
of \(A\) is nonzero. The projected repeated readouts span a plane
containing \(S\) and an independent direction \(C\) with nonzero
\(f_0\) coordinate. They have rank at most two by their nontrivial
offset relation, and rank at least two by the two stated directions.
Their full span has dimension three and contains \(I\), by the
nonzero full offset-weighted sum. We write
\(W-\widehat S=\kappa e\).

Use the earlier coordinates \(P,Q,h+d_A\) for \(A\), where the third
readout is on \(I\), the principal offsets are zero, and \(h\) is the
third homogeneous form. Rescale \(e\) to be the third readout. The
homogeneous scalar function \(z\) on the grid is proportional to the
doubled output of \(A\) on \(e\).

### Off-diagonal ranks and clean quotient channels

On either input side, the repeated readouts give three independent
simple tensors on the side vector of \(z\). After projection along
\(I\) they give two, with output span \(S+C\). The partner \(w\) adds
one in both counts, because its side vector is independent of the
side vector of \(z\). The side vectors of \(m,n\) are independent,
and their common quotient readout \(T\) is independent of \(S,C\).
They add two in both counts. Thus the full side span has dimension
six, and the span projected along \(I\) has dimension five. The
off-diagonal formula for a line intersection gives rank
\(12+6+6+5+5=34\).

In the kernel of the off-diagonal projection, work first modulo
\(I\) in the four scalar channels given by the \(A\) quotient, \(S,T\)
and \(C\). Let \(r_B\in\{3,4\}\) be the mixed rank of the four
effective \(B\) shapes.

- The \(A\) quotient gives \(10+r_B\) ranks. The principal pair and
  the available constant give nine in the same-orbit sector. The
  third square adds its nonradial quadratic restriction on the
  pair's common zero plane. The effective \(B\) squares give
  \(r_B\) further ranks in their diagonal mixed block.
- In \(S\), summing the three repeated input changes against the
  same affine form gives the homogeneous direction \(z\) times that
  form, since their quotient offset-weighted sum is zero. Together
  with \(w\) this gives the clean pair's nine same-orbit ranks including
  the constant. A nonreceiving square has a nonradial restriction
  on the receiving pair's zero plane. It adds one, and the \(A\)
  diagonal mixed block adds three, for a total of 13.
- In \(T\), the clean pair gives nine ranks including the constant.
  The repeated square span supplies \(z\) and \(z^2\). The form \(z\)
  is outside the mean plane of \(m,n\) by independence of the four
  harmonic rows. Its restriction to their common zero plane is
  nonzero, and the square of that restriction is nonradial. These
  are two independent ranks modulo the pair and its radial
  identifications. The \(A\) diagonal mixed block adds three, giving 14.
- In \(C\), choose repeated input changes \(\alpha_i g\) with a
  common arbitrary affine form \(g\) on \(B\). Their \(f_0\) output
  is proportional to
  \((z\sum_i\alpha_i\nu_i+\sum_i\alpha_i\nu_i a_i)g\).
  The two linear functionals on \(\alpha\) are independent, since
  all \(\nu_i\ne0\) and the offsets are distinct. Hence the choices
  \((0,1)\) and \((1,0)\) of these two coefficients give all affine
  forms and \(z\) times all homogeneous linear forms. They give
  nine ranks. The two radial squared lengths restrict independently
  to \(z=0\), so the four products with \(z\) stay independent
  modulo constants and radial identities. The squares \(w^2,m^2,n^2\)
  add three more ranks by the restriction argument below, and the
  \(A\) diagonal mixed block gives three. This gives 15 in \(C\).

For the last restriction, use \(z=X_1+\sigma Y_1\),
\(w=X_2-\sigma Y_2\) and write the other pair's reflected map as
\(\rho F_\omega\), in the notation of the slot landing proof.
The two target slices are independent, so \(\sin\omega\ne0\).
On \(z=w=0\) the gradients of \(m,n\) are orthogonal of equal
nonzero length, because the difference of the two scaled reflections
has scalar positive Gram matrix. The radial restrictions there are
proportional. In a relation among \(w^2,m^2,n^2\) and the two radial
forms on \(z=0\), the coefficients of \(m^2,n^2\) must therefore
agree. Their sum contains a nonzero \(Y_1w\) coefficient from
\(2\rho X^\top F_\omega Y\) on \(z=0\). The other forms have zero
coefficient there. This removes both \(m^2,n^2\) from the relation.
Finally \(w^2\) and the two radial forms are independent on \(z=0\),
since the left radial form includes \(2\sigma wY_2\) in coordinates
\((w,Y_1,Y_2)\). This proves the three claimed ranks.

The \(C\) directions are counted by projection first. The constructions
in the other three channels have zero \(C\) component, and within
those channels the chosen input changes and output-square copies are
supported on separate quotient lines. Thus the quotient count in
the cross-null kernel is at least \(52+r_B\).

### Directions in \(I\) and the last rank-two normal calculation

The nine square tables give nine ranks supported on \(I\). Their
intersection with the scalar \(A\) sector is generated by
\(1,z,P^2,Q^2,(h+d_A)^2\), and, if \(r_B=3\), by the effective
\(B\) mixed-null doubled form \(f\) as well. This follows by first
using \(1,z,z^2\) for the repeated squares and then taking the
kernel of the \(B\) diagonal mixed projection on the four
effective squares. If \(r_B=3\), the mixed-null coefficients on
the two homogeneous pairs are opposite and nonzero within each
pair. The two left doubled axes are independent in the common
right-rotated coordinates, so \(f\ne0\).

The six-restriction calculation in the split-pair line proof applies
to \(P^2,Q^2,z\) and the radial forms on \(h=0\). It uses the
homogeneous \(A\) triple and the proportionality between \(z\) and
the doubled output of \(A\). Therefore the third \(A\) input
variations \((h+d_A)\) times affine \(A\) forms contribute at least
three more ranks modulo the squares. Indeed their only possible
kernel multipliers are in the span of \(h+d_A\) and \(1\), and the
constant multiplier is available in the kernel exactly when \(h\)
belongs to the square span. This yields four ranks when \(r_B=4\),
or when \(r_B=3\) and \(f\) is not proportional to \(h\). The
same restriction calculation gives the independent \(PQ\) direction
from the \(A\) principal pair. All these supported directions have
zero \(B\) mixed-skew coordinate when \(r_B=3\).

For \(r_B=4\) the sum is already at least \(34+56+14=104\).
For \(r_B=3\) and \(f\) not proportional to \(h\) it is at least
\(34+55+14=103\). In the remaining case the count gives at least
102. Summing the three repeated input changes in the direction \(w\)
and taking the partner input change in direction \(-z\) gives,
up to scale,
\[
e(\eta w-\kappa zw).
\]
If \(\kappa\ne0\), the \(B\) mixed-skew projection of \(zw\) is
nonzero and gives rank 103.

Suppose then that the rank is exactly 102, \(r_B=3\), \(f\) is
proportional to \(h\), and \(\kappa=0\). The effective \(I\) weights
of \(B\) are zero. In fact they are mixed-null, and a nonzero
mixed-null relation has opposite nonzero coefficients at \(z,w\),
whereas \(\kappa=0\) makes these coefficients equal. Hence the
doubled output of \(B\) on \(I\) vanishes and \(d_A=0\).

Vary the effective \(B\) weights on \(I\) along the mixed-null
vector, with real parameter \(s\), keeping all harmonic forms and
repeated offsets fixed. This makes \(\kappa'(0)\ne0\). Vary \(d_A\)
to cancel the change in \(I\)-valued doubles of \(B\), which is
possible because \(f\) is proportional to \(h\). To specify actual
readout changes \(i_i(s)e\) at the three repeated slots, prescribe
their sum to give the desired effective \(I\) change at \(z\),
prescribe \(\sum_i a_i i_i(s)=0\) to preserve \(\eta\), and
choose \(\sum_i a_i^2 i_i(s)\) to compensate the total change of
the constant term in \(I\). The Vandermonde matrix on the three
distinct offsets is invertible. This produces an analytic exact
curve and uses only readouts of the existing units for the constant.

At the base point \(w\) is a doubled \(A\) function on the grid.
The counted supported directions contain the whole homogeneous
quadratic \(A\) sector including constants when \(d_A=0\). In fact
\(1,z,P^2,Q^2,h^2\), the three new homogeneous products of \(h\),
and \(PQ\) have rank nine by the same restriction calculation.
Choose a representative of \(\eta ew\) from these directions.
Continue it along the exact curve using those \(A\) input changes
and square readout changes in \(I\). Its image stays cross-null,
supported on \(I\), and has zero \(B\) mixed-skew projection.
Subtract it from the repeated-partner variation to obtain a
right-null vector at the base point. The derivative of its
Jacobian image along the curve has nonzero \(B\) mixed-skew
component \(-\kappa'(0)e\,\mathrm{skew}(zw)\). At rank 102 the
counted directions span the Jacobian image, and their supported
cross-null part has zero \(B\) mixed skew. The derivative is
therefore outside the image. The earlier normal quadratic argument
gives \(\lambda\ge103/2\).

## The six-unit branch with a plane intersection

Suppose now that \(I=E_A\) in the \((3,6,0)\) occupancy. Both
constant radial terms vanish by the two exclusions above. The
support argument for the offset-only constant works in the plane
quotient as well, since the projected output still has dimension
three. It gives three common homogeneous forms \(z+a_i\) with
distinct offsets and the projected clean pairs \(z,w\) and \(m,n\).
The other three offsets are zero by the projected fundamental
equation and independence of the four effective harmonic forms.

Let \(R_j=\sum_i a_i^jV_i\) for \(j=0,1,2\), using the three
repeated \(B\) readouts. The projected \(R_0\) is the receiving
line readout \(S\), the projected \(R_1\) is zero, and the projected
\(R_2=C\) has nonzero constant-channel component. As full output
vectors, \(R_1=\eta e\) with \(\eta\ne0\) and \(e\) on the \(A\)
doubled-output line. Here exactness uses the nonzero doubled
output of \(A\). The Vandermonde matrix gives the same span for
\(R_0,R_1,R_2\) and for the three repeated readouts. This span has
dimension three and its projection along \(I\) has dimension two,
namely \(\operatorname{span}\{S,C\}\).

The full \(B\) output span is five-dimensional because it already
contains \(E_A\) and the exact target spans all five output
directions. Thus \(B\)'s mixed rank is three by the dimension
bound. Its four effective homogeneous readouts consist of \(R_0\)
and those at \(w,m,n\), with scalar constant-channel weight zero.
Choose their \(E_A\) components along the complement \(E_B\) in the
zero-constant subspace of the \(B\) quotient lift. The mixed target
has zero \(E_A\) component, so the four \(E_A\) coefficients are
multiples of the one mixed-null coefficient vector, with a common
vector \(v\in E_A\). The full span \(U_B\) is contained in
\(E_B+\operatorname{span}\{v,e,R_2\}\), so \(e,v\) are independent.
The mixed-null coefficient vector has opposite nonzero entries
within each effective pair. Its scalar doubled function \(f\) is
nonzero by their independent left doubled axes, as in the line
case. Hence the \(A\) fundamental lies on the line of \(v\) and
is nonzero.

The \(A\) harmonic rows are independent and every two of their
readouts are independent. Thus an \(A\) fundamental with output
rank one means exactly one offset is nonzero. The third \(A\)
readout is on \(e\), so the offset-bearing row is one of the
principal pair. Label its form \(P+d\), the other \(Q\), and the
third \(h\). In this notation \(d\ne0\) and \(f\) is proportional
to \(P\) on the grid, by the fundamental cancellation.

### Off-diagonal and projected ranks

On either input side the \(B\) simple-tensor span has dimension
six and its projection along \(I\) has dimension five, by the
same \(3+1+2\) and \(2+1+2\) counts as above. Its projection kernel
is the line on \(e\) with the corresponding side vector of \(z\):
the repeated first moment gives this tensor and the difference
of dimensions is one. The \(A\) side span has dimension three.
Its intersection with tensors whose output lies on \(e\) is the
third unit's side tensor, since modulo \(e\) the principal readouts
are on the same nonzero line and their side coordinates are
independent. In each off-diagonal block the two orbits therefore
give dimensions six and twelve with intersection one. The total
off-diagonal rank is 34.

In its kernel, project along \(I=E_A\). The scalar \(B\) channels
\(S,T,C\) give respectively \(13,14,15\) ranks by the same
constructions as in the line case. In particular, summing all
three repeated input variations gives the clean \(z\) variation
in \(S\), the scalar copies of \(z,z^2\) remain available in \(T\),
and the independent weighted sums in the constant channel
remain available in \(C\). The \(A\) squares still give three
independent \(A\) diagonal mixed directions in each of these
channels, since their harmonic parts are unchanged by the single
offset. Thus the projected count in the cross-null kernel is 42.

### Supported ranks in the intersection plane

The square tables give 18 ranks in \(I\). In each scalar channel
there, their intersection with the scalar \(A\) sector is
\[
D_A=\operatorname{span}\{1,z,P,P^2,Q^2,h^2\}.
\]
Indeed the repeated squares give \(1,z,z^2\) and the effective
\(B\) mixed-null relation gives \(f\), proportional to \(P\).
The three \(A\) squares then give \(P^2,Q^2,h^2\); the offset in
\((P+d)^2\) is removed with \(1,P\). Independence of the other
effective \(B\) mixed combinations shows that these exhaust the
intersection.

The plane split-pair rank calculation for \((3,5,1)\) applies to
this \(D_A\) and to the same triple shapes \(P+d,Q,h\). For
completeness, in the first two \(A\) readouts as basis, the triple
input variations have the two scalar components
\((P+d)L_1+\gamma hL_3\) and \(QL_2+\nu hL_3\), with affine
\(L_j\) and \(\gamma\nu\ne0\). If both components lie in \(D_A\),
their linear parts force the constant terms of \(L_2,L_3\) to
vanish and the homogeneous part of \(L_1\) to be proportional to
\(P\). The restriction on \(h=0\) used in that calculation forces
\(L_3\) to be proportional to \(h\). Finally the restriction on
\(Q=0\) bounds the remaining choice of homogeneous \(L_2\) by
dimension two: at least four independent restrictions survive
among \(P^2,Q^2,h^2,z\) and the two radial forms, in both cases
\(r+t=0\) and \(r+t\ne0\). The kernel is thus at most
\(2+1+2=5\)-dimensional on the 15 triple input variations.
They add at least ten ranks supported in \(I\) modulo the squares.

The successive counts give
\(\operatorname{rank}J\ge34+42+18+10=104\), hence
\(\lambda\ge52\) in this plane-intersection branch.

## A zero projected readout on a clean slot in the five-unit plane branch

Consider the \((3,5,1)\) occupancy with \(I=E_A\), and with a
zero projected readout in \(B\) modulo \(I\). Suppose its
homogeneous form is proportional to a clean slot. Then
\(\lambda\ge103/2\).

### Shape and the first 102 ranks

The four other units are two clean pairs modulo \(I\).
In normalized reflected coordinates call them \(z,w\) and
\(m,n\), with projected readouts \(S,T\) and right-to-left
ratios \(\sigma,-\sigma\) and \(\rho,-\rho\).
Normalize the extra form to \(z+b\) by moving its scale
into its readout. Its offset is nonzero, because only this
extra unit can provide the fundamental that cancels the
nonzero doubled output of \(A\). Its readout is \(\kappa e\),
where \(e\) is the third \(A\) readout on the doubled line
and \(\kappa\ne0\).

Here \(U_B=E_A+E_B\) has dimension four, and the constant
unit's readout is independent of this subspace by exactness.
The mixed rank of \(B\) is three. Merging the extra slot
in the homogeneous part leaves four mixed matrices with the
same rank. Their \(I\) output coefficients are multiples
of the same mixed-null vector. The coefficients are
opposite, and nonzero, inside both pairs, since the pair sums
have independent trace-free directions and the trace equation
relates the pair differences. Write \(v\) for a readout
direction of this mixed-null part in \(I\). The directions
\(v,e\) are independent, since otherwise all five \(B\) readouts
would lie in \(E_B+\mathbb R e\). The doubled output of \(B\)
is along \(v\), with a nonzero scalar function \(f\). In the
common right-rotated coordinates its doubled codes are
\(1-(\sigma/\rho)u_0\) and
\(\sigma^2(1-(\rho/\sigma)u_0)\), where \(u_0\) is the second
pair's first-axis code relative to the receiving axes.
Here \(|u_0|=1\) and \(\operatorname{Im}u_0\ne0\), since the
left doubled directions of the effective pairs are independent.

The three \(A\) harmonic rows are independent and every two
\(A\) readouts are independent. Since its fundamental output
has rank one on \(\mathbb R v\), exactly one \(A\) offset is
nonzero. As \(e,v\) are independent, that offset is on a
principal slot. Denote the forms by
\(P+d,\ Q,\ h\), with \(d\ne0\), and normalize \(v\) to be
the readout of \(P+d\). Use
\[
 P=x_1+r y_1,\qquad Q=x_2-r y_2,\qquad
 h=c(x_1+t y_1)+s(x_2+t y_2),\qquad c^2+s^2=1,\quad csrt\ne0.
\]
The mixed trace equation gives \(V_Q=v+(t/r)e\).
Exactness gives \(f\) proportional to \(P\).
The four nonextra \(B\) readouts can therefore be written
\[
 S+\xi v-\kappa e,\quad S-\xi v,\quad
 T+\xi'v,\quad T-\xi'v ,
 \qquad \xi\xi'\ne0.
\]

The off-diagonal projection has rank \(30\). The \(A\) simple
tensor span on either side has dimension three and its
intersection with output on \(\mathbb R e\) is the third side
tensor. The corresponding \(B\) span has dimension five
and projected dimension four, with kernel
\(\mathbb R e\otimes\mathbb R z_{\rm side}\).
The two orbit contributions to each off-diagonal block thus
have dimensions six and ten, with a one-dimensional intersection.

In the full cross-null kernel, project the output modulo
\(I\). The \(S\) channel gives 13 ranks from the nine own-pair
directions including a constant, a nonreceiving square with
nonradial restriction, and three \(A\) mixed directions.
The \(T\) channel gives 14 ranks. Its clean pair gives nine,
the square span supplies \(z,z^2\) with independent linear
and nonradial quadratic restrictions on the pair zero plane,
and the \(A\) mixed block gives three. Indeed \(1,z,z^2\)
belong to the square span by the extra square, the original
\(z\) square, and the constant unit, and \(z\) is outside
the nonreceiving mean plane. The constant output channel
gives 15 ranks from nine additive functions and six diagonal
mixed ranks of the two orbits. These constructions are all
cross-null. Their projected total is 42.

The square span gives 18 directions supported on \(I\), with
scalar intersection in the \(A\) sector equal to
\[
 D_A=\operatorname{span}\{1,z,P,P^2,Q^2,h^2\}.
\]
This uses \(1,z,z^2\) and the effective \(B\) mixed-null
function \(f\) proportional to \(P\). The earlier plane
triple calculation for the same \(D_A\) and \(P+d,Q,h\)
gives at least ten further directions from the within-orbit
\(A\) input variations. These 28 supported directions have
zero \(B\) mixed-skew projection. A clean nonreceiving
rotation produces a nonzero \(B\) mixed-skew direction on
\(v\), and the extra input derivative in direction \(w\)
gives the independent \(B\) mixed-skew direction from
\(\kappa e(z+b)w\). Their independence follows from
\(e,v\) independent and the nonzero skew parts of \(mn,zw\).
The count so far is \(30+42+18+10+2=102\).

### Radial directions and the case \(t=-r\)

The usual radial variations on the clean pairs, with the
constant removed, give pure \(A\) fundamentals
\((2\xi v-\kappa e)G_z\) and \(2\xi'v G_m\).
The pure codes of \(G_z\) in the receiving \(B\) axes are
\(1,-\sigma^2\); those of \(G_m\) are \(u_0,-\rho^2 u_0\).
Divide, separately on each side, by the corresponding codes
of \(f\). With \(q_0=\sigma/\rho\) the two complex ratios are
\[
 \begin{array}{c|cc}
 &\text{left}&\text{right}\\ \hline
 G_z&L=(1-q_0 u_0)^{-1}&
 R=-(1-q_0^{-1}u_0)^{-1}=\overline L-1\\[2mm]
 G_m&u_0/(1-q_0u_0)=(L-1)/q_0&
 -q_0^{-2}u_0/(1-q_0^{-1}u_0)=\overline L/q_0 .
 \end{array}
\]
On the \(A\) side, the scalar input function with these
ratios has harmonic codes proportional to the left ratio
and \(r\) times the right ratio, because \(f\) is proportional
to \(P\). If the frequency alias conjugates the ratios, it
conjugates both together. This does not alter the graph
membership tests below.

First let \(t\ne-r\). The principal mean plane in \(A\) is
the graph of \(\operatorname{diag}(r,-r)\). The difference
between the right vector of \(G_z\) and this map applied
to its left vector is proportional to \((-r,0)\), by
\(R=\overline L-1\). The corresponding vector for \(h\) is
\(((t-r)c,(t+r)s)\). The two are independent, so
\(G_z\notin\operatorname{span}\{P,Q,h\}\).
Upon projection of the supported output to \(I/\mathbb R v\),
the pure \(A\)-fundamental part of the square span and \(A\)
own input variations is confined to \(\operatorname{span}
\{P,Q,h\}\). Indeed, only \(P\) has a nonzero offset and
the readout of that unit vanishes in this projection.
The earlier two supported directions with independent
\(B\) skew cannot contribute to a pure direction. Therefore
\((2\xi v-\kappa e)G_z\) adds rank 103.

Now let \(t=-r\), so \(V_Q=v-e\). In this paragraph set
\(p=P,\ \ell=x_1-r y_1,\ q_1=Q,\ k=x_2+r y_2\); thus
\(h=c\ell+s q_1\). The scalar homogeneous square comparison
space, including the two radial forms, is
\[
 \mathcal R=\operatorname{span}\{p^2,q_1^2,h^2,Z,\,
 p^2+\ell^2+q_1^2+k^2,\,p\ell+q_1k\},
 \qquad
 Z=\tfrac{c^2}{2}(p^2+\ell^2-q_1^2-k^2)+cs(pk+\ell q_1).
\]
Indeed the pure double of \(A\) is along \(e\), from the
pure quadratic part of \(h^2-Q^2\) after removing mixed
terms. Its homogeneous representative is \(Z\), proportional
to \(z\) up to constants on the grid. The remaining two
displayed forms are the sum and difference of the left
radial form and \(r^2\) times the right radial form, up to
nonzero factors.

Consider a pure \(A\)-fundamental supported direction \(vF+eG\)
from the counted \(A\) inputs and square copies. With affine
multipliers \(L_1,L_2,L_3\), the \(A\) input components are
\[
 (P+d)L_1+Q L_2,\qquad -Q L_2+h L_3
\]
in the basis \(v,e\). Write \(\ell_j\) for their homogeneous
parts. The second homogeneous component has to lie in
\(\mathcal R\) and in the degree-two ideal of \(q_1,h\).
The intersection is
\[
 \operatorname{span}\{q_1^2,h^2,p\ell+q_1k\}.
\]
In fact setting \(q_1=h=0\) also sets \(\ell=0\), and the
\(pk,\ k^2,\ p^2\) coefficients successively exclude \(Z\),
the sum radial form, and \(p^2\), while the other three
generators vanish on that plane. Consequently for scalars
\(A_0,B_0,C_0,D_0\) one can write
\[
 \begin{aligned}
 -q_1\ell_2+h\ell_3&=A_0q_1^2+B_0h^2+C_0(p\ell+q_1k),\\
 \ell_2&=-A_0q_1-C_0 k+C_0(s/c)p+D_0h.
 \end{aligned}
\]
The second line follows by writing
\(p\ell+q_1k=(p/c)h+q_1(k-(s/c)p)\) and using
the sole linear-multiplier syzygy between \(h\) and \(q_1\).

The first homogeneous component \(p\ell_1+q_1\ell_2\) also
lies in \(\mathcal R\). Its \(q_1k\) coefficient is
\(-C_0\) and must equal its \(p\ell\) coefficient by the
displayed generators of \(\mathcal R\). Its \(pq_1\)
coefficient must vanish. These two comparisons force
\(\ell_1\in\operatorname{span}\{p,k,h\}\). Taking the sum
of the two scalar components cancels the \(Q\)-input term
and leaves the linear terms along \(d\ell_1,p,h\); the
only linear term from \(D_A\) is along \(p\).
Thus every earlier pure supported direction \(vF+eG\)
satisfies \(N(F+G)=0\), where \(N\ne0\) annihilates
\(\operatorname{span}\{p,k,h\}\).

The plane spanned by \(p,k\) is the graph of the scalar
map \(r\operatorname{Id}\) from left to right. For \(G_z\)
and \(G_m\) the two differences from that graph are,
respectively, proportional to the complex numbers
\(-1-2\mathrm i\operatorname{Im}L\) and
\((1-2\mathrm i\operatorname{Im}L)/q_0\). They are linearly
independent over the reals because
\(\operatorname{Im}L\ne0\). Adding \(h\) to the graph gives
only one more line of such differences. Hence at least one
of \(N(G_z),N(G_m)\) is nonzero. If \(N(G_m)\ne0\), the
nonreceiving radial direction adds rank 103. Otherwise
the receiving radial direction does so unless
\(2\xi-\kappa=0\).

If \(2\xi-\kappa=0\) and the rank is exactly 102, vary
\(\kappa\) along an analytic curve with \(\kappa'(0)\ne0\).
Keep \(\kappa b\) fixed, and change the original \(z\) readout
by the opposite change along \(e\). The two \(z\) slots then
retain their homogeneous and fundamental outputs:
\[
 (S+\xi v-\kappa e)z^2+\kappa e(z+b)^2
 =(S+\xi v)z^2+2\kappa b\,ez+\kappa b^2e.
\]
The constant unit compensates the last term's change.
This is an analytic exact deformation. The \(A\) input
images are fixed along it, and the square span is fixed
because it still contains the same \(1,z,z^2\). At the base
point the receiving radial is a pure direction in the
rank-102 image, so it can be represented by the earlier
\(A\) inputs and square copies, since their two additional
skew directions are independent. Continue a representative
of this fixed function smoothly and subtract it from the
receiving radial variation. The corrected variation is
right-null at the base, and the derivative of its image
is \(-\kappa'(0)eG_z\), detected by \(N(F+G)\). This
produces the nonzero mixed normal Hessian of the earlier
exact-deformation argument and gives \(\lambda\ge103/2\).

The nonlanding zero-projection configuration is treated next.

## A nonlanding zero projected readout in the five-unit plane branch

Continue with the \((3,5,1)\) occupancy, \(I=E_A\), and one
zero projected readout in \(B\). Suppose its homogeneous form
\(p\) is not proportional to any slot in the four-unit clean
quotient of \(B\). Then \(\operatorname{rank}J\ge103\).

### Mixed and pure structure

The zero projected slot is \(p+b\) with readout \(\kappa e\),
where \(e\) is the third \(A\) readout, \(b\kappa\ne0\), and
\(p\) is proportional to the \(A\) doubled function. The same
nonzero left and right doubled codes of the effective \(A\)
triple as in the five-unit line proof make \(p\) bilateral.
The other four \(B\) slots form two clean homogeneous pairs
in the quotient. As in the slot-landing case \(U_B=E_A+E_B\),
the full \(B\) mixed rank is three, and its constant unit's
readout supplies the independent output direction. The
mixed tensor of \(p\) lies in the span of the other four
because the \(B\) mixed output on \(e\) must vanish.
Consequently those four matrices also have mixed rank three.

Use the common right rotation making all \(B\) mixed matrices
symmetric. Normalize the clean pair ratios to \(\sigma,-\sigma\)
and \(\rho,-\rho\), and the extra left length to one, with
signed ratio \(\tau\ne0\). The pair axes' normalized doubled
codes \(Q_0,Q_\vartheta\) are independent by mixed rank three.
Membership of \(p\) in either pair mean plane would make its
left direction an eigenvector of that pair's reflection,
since its right vector is collinear with its left vector.
It would therefore be proportional to one of its slots.
The nonlanding assumption puts \(p\) outside both mean planes.

Write the \(B\) doubled output as \(v f+e g\) for a suitable
\(v\) independent of \(e\) in \(I\). The \(v\)-component is
a nonzero mixed-null combination of the four clean slots.
Indeed the extra readout lies on \(e\), and if the clean
readout components transverse to \(e\) were zero, the
full \(B\) output span would have dimension at most three.
In particular \(f\) has codes proportional to
\((1,-\sigma/\rho;\sigma^2,-\sigma\rho)\) on the left and
right doubled axes. The two vectors \(f,g\) are independent.
To see this, put \(Q_p=A_*Q_0+B_*Q_\vartheta\), and let
\(D_1,D_2\) be the differences of the respective two clean
pair \(e\)-weights. In units suppressing the common factor
\(1/2\), the \(e\)-doubled code is
\[
 (D_1+\kappa A_*,D_2+\kappa B_*;\
   \sigma^2 D_1+\kappa\tau^2 A_*,
   \rho^2 D_2+\kappa\tau^2 B_*).
\]
If this were along \(f\), the comparison of left and right
coefficients and the mixed trace equation
\(\sigma D_1+\rho D_2+\kappa\tau=0\) would give
\[
 (\tau^2-\sigma^2)A_*=(\tau^2-\rho^2)B_*=0,\qquad
 \tau=\sigma A_*+\rho B_* .
\]
If both coefficients are nonzero, all three ratios have
the same magnitude. The last equation then forces a signed
sum \(A_*\pm B_*\) to have modulus one, contrary to
\(1=A_*^2+B_*^2+2A_*B_*\cos(2\vartheta)\) with
\(|\cos(2\vartheta)|<1\). If one coefficient is zero, the
other is \(1\) or \(-1\) and the second equation makes \(p\)
proportional to the corresponding clean slot. This too
contradicts nonlanding.

Use \(P+d_P,Q+d_Q,h+d_h\) for \(A\), with
\(P=x_1+r y_1,\ Q=x_2-r y_2\) and
\(h=c(x_1+t y_1)+s(x_2+t y_2)\), in the earlier normalization.
Use output basis \(v_A=V_P,e=V_h\). The mixed trace gives
\(V_Q=v_A+(t/r)e\). Since \(f\) is the nonzero \(B\) doubled
function in the quotient along \(e\), exactness makes it
proportional to \(d_P P+d_Q Q\). At least one of the
principal offsets is nonzero. If exactly one is nonzero,
\(d_h\ne0\) because the \(A\) fundamental output has rank
two, as follows from the independence of \(f,g\).

### The first 93 ranks

The \(B\) simple tensor span on each side has dimension five
and projected dimension four. The projection kernel is
\(\mathbb R e\otimes\mathbb R p_{\rm side}\). The \(A\)
span has dimension three and its intersection with output
on \(\mathbb R e\) is the third side tensor. Each
off-diagonal mixed block therefore has rank \(6+10-1=15\),
for a total of 30.

In the cross-null kernel, project output modulo \(I\).
Each clean \(B\) channel has nine own-pair directions with
the constant, one from the other pair's square, and
one from the extra square. The latter has a nonzero
linear restriction \(2bp\) on the pair zero plane since
\(p\) lies outside its mean plane, whereas the other
added square has nonradial quadratic restriction.
Three \(A\) diagonal mixed directions give 14 in each
\(B\) channel. The constant-unit channel adds 15, using
the nine additive functions and the two diagonal mixed
projections of combined rank six. Thus the projected
cross-null count is 43.

The square span gives 18 supported ranks on \(I\).
There are two more \(I\)-supported directions whose \(B\)
mixed-skew projections are independent. An own-orbit
input perturbation of the extra bilateral slot gives a
nonzero skew projection on \(e\). In a clean pair,
a rotation input syzygy gives the product of its two
forms with output on the difference of their full
readouts. Their projected readouts coincide. Modulo \(e\)
their difference is nonzero, because the transverse
mixed-null \(B\) weights have opposite nonzero coefficients
in both pairs. Thus this second skew projection is
independent of the extra unit's. The resulting count is
\(30+43+18+2=93\); the \(A\) input changes counted next
have zero \(B\) mixed-skew projection.

### Ten supported ranks from the triple

Let \(D_A\) be the intersection of the scalar square span
with the \(A\) sector (constant, \(A\) fundamentals, \(A\)
doubles and \(A\) diagonal mixed). The two-dimensional
kernel of the \(B\) mixed projection of its five squares
supplies \(f\) and a function whose homogeneous part in
the \(A\) coordinates is proportional to \(p\), with
linear part in the \(A\) fundamentals. In fact the first
is the clean mixed-null combination, and the second
comes from canceling the extra \(p\) mixed matrix using
the \(e\)-weighted clean readouts. On the grid it has
nonzero \(B\)-fundamental term \(2\kappa b p\), and an
\(A\)-fundamental part equal to the \(e\)-component of
the \(B\) doubles in those readout coordinates. Including
the constant and the three \(A\) squares gives \(D_A\).
Its purely linear part modulo constants is the single line
\(\mathbb R f\): the three \(A\) mixed terms are independent,
and the second \(B\) mixed-null combination has nonzero
\(A\)-doubled term \(2\kappa b p\).

When testing homogeneous \(A\) quadratics, let
\[
 \mathcal R=\operatorname{span}\{P^2,Q^2,h^2,z,U,V\},
 \qquad U=\|x\|^2,\quad V=\|y\|^2 ,
\]
where \(z\) represents the homogeneous \(A\)-doubled
function proportional to \(p\). This is the homogeneous
part of \(D_A\) together with the radial forms for
evaluation. Its restriction to \(h=0\) has rank five
and does not contain \(PQ\), by the six-form calculation
in the split-pair line proof. Indeed the effective
\(A\) triple has the same mixed trace relation and
doubled output used there. In particular \(\mathcal R\)
has dimension six and the kernel of restriction to
\(h=0\) is the line of \(h^2\).

Let \(L_1,L_2,L_3\) be the three affine variations of
the triple, with homogeneous parts \(\ell_1,\ell_2,\ell_3\).
In the output basis \((v_A,e)\) their quadratic
components are
\[
 P\ell_1+Q\ell_2,\qquad (t/r)Q\ell_2+h\ell_3 .
\]
The restriction of \(\mathcal R\) to \(P=Q=0\) has
rank two. The radial forms are proportional there and
\(h\) restricts nontrivially. The \(z\) restriction is
a nonzero multiple of the restriction of \(h^2\) modulo
a radial term. For this last assertion let
\[
 F_0=\operatorname{diag}(1,-1),\qquad
 Q_n=\begin{pmatrix}C&S\\S&-C\end{pmatrix},
 \quad C=c^2-s^2,\quad S=2cs\ne0 .
\]
The homogeneous \(A\) doubled function is given, up to
scales and radial terms, by
\[
 h^2-\frac{t}{2r}(P^2-Q^2)-t\,x^\top Q_n y.
\]
On \(P=Q=0\) one has \(x=-rF_0y\) and
\(x^\top Q_n y=-r C\|y\|^2\). This proves the assertion.
It also identifies a basis for the kernel of restriction
of \(\mathcal R\) to this plane:
\[
 P^2,\quad Q^2,\quad P y_1-Q y_2,\quad
 P(C y_1+S y_2)+Q(S y_1-C y_2).
\]
The third expression follows from \(U-r^2V\) after
removing \(P^2,Q^2\). The fourth comes from
\(x^\top Q_n y+r C V\) after substituting
\(x=(P,Q)-r F_0 y\). These four forms are independent
since \(S\ne0\), and the kernel dimension is four.

Consequently \(P\ell_1+Q\ell_2\in\mathcal R\) holds exactly
for multipliers of the form
\[
 \begin{aligned}
 \ell_1&=A_0P+\tau_0 Q+c_0y_1+d_0(Cy_1+Sy_2),\\
 \ell_2&=B_0Q-\tau_0 P-c_0y_2+d_0(Sy_1-Cy_2).
 \end{aligned}
\]
The free \(\tau_0\) is the syzygy between the two
independent linear forms. These choices give an arbitrary
\(\ell_2\), with one further independent coefficient
\(A_0\). For the second equation, restricting to \(h=0\)
imposes exactly one independent scalar condition on
\(\ell_2\). The target restriction of \(\mathcal R\)
has codimension one and \(PQ\) is outside it, so the
condition is nontrivial (take \(\ell_2=P\)). It does not
constrain the free coefficient \(B_0\) because \(Q^2\)
belongs to \(\mathcal R\). The condition is also sufficient
for finding \(\ell_3\): after choosing a lift in
\(\mathcal R\) of the restricted form, the difference
is divisible by \(h\). Its solutions differ only by a
multiple of \(h\), from the one-dimensional restriction
kernel of \(\mathcal R\). Thus the homogeneous kernel
has dimension five on the twelve homogeneous inputs,
giving seven independent quadratic directions modulo
the squares.

If both \(d_P,d_Q\) are nonzero, the three offset variations
add three linear directions modulo the square span.
The scalar \(f\) has both \(P,Q\) components, the readouts
\(V_P,V_Q\) are independent, and \(h\) is independent
of \(P,Q\). Accordingly a combination of the three
offset images can belong to \(I\otimes\mathbb R f\)
only with all three coefficients zero. This gives
ten supported ranks in this case.

Otherwise assume \(d_P\ne0,d_Q=0\), exchanging principal
slots if needed. Here \(f\) is proportional to \(P\) and
\(d_h\ne0\). In basis \((v_A,e)\) the \(e\)-fundamental
of \(A\) is solely \(2d_h h\), so the linear parts of
all terms of \(D_A\) are contained in \(\operatorname{span}\{P,h\}\).
The \(Q\) and \(h\) offset variations add two linear
directions modulo \(I\otimes\mathbb R f\).
There is a third rank from the homogeneous kernel.
In the displayed multiplier formulas the second equation
on \(h=0\) imposes one condition on \((\tau_0,c_0,d_0)\)
and leaves \(A_0,B_0\) free. The map from
\((\tau_0,c_0,d_0)\) to \(\ell_1\) modulo \(P\) is injective
because \(S\ne0\). Thus the feasible \(\ell_1\) span has
dimension three. It does not contain \(Q\): setting
\(\ell_1=Q\) would give \(\ell_2=B_0Q-P\), which violates
the condition \(PQ\notin\mathcal R|_{h=0}\).
We can therefore choose a homogeneous kernel element with
\(\ell_1\notin\operatorname{span}\{P,Q,h\}\).
Subtract representatives in \(D_A\) and radial identities
to cancel both quadratic components of its image. In
the \(v_A\)-component the linear part \(d_P\ell_1\)
cannot be canceled by this subtraction or by offset
directions, whose linear parts are confined to
\(\operatorname{span}\{P,Q,h\}\). It gives the third
independent linear direction and again ten supported ranks
from the triple.

Combining the counts proves \(\operatorname{rank}J\ge103\)
and \(\lambda\ge103/2\). The slot-landing result and this
nonlanding result together cover the plane intersection
with one zero projected \(B\) readout.

## A rank-three slot landing in the five-unit line branch

Consider the \((3,5,1)\) line branch with one zero projected
\(B\) readout, effective \(B\) mixed rank three, and extra
homogeneous form proportional to a clean slot. Write the
normalized extra form as \(z+b\), with readout \(\kappa e\),
where \(e\) is the third \(A\) readout and \(\kappa b\ne0\).
Let \(f\) be the homogeneous clean \(B\) mixed-null doubled
function. This section proves \(\lambda\ge103/2\) under the
additional condition that \(f\) is proportional to the third
\(A\) harmonic form \(h\).

### Projected ranks and the first supported directions

Write the \(A\) forms as \(P,Q,h+d\), the homogeneous principal
pair having signed ratios \(r,-r\), and the third form
\(h=h_L+h_R=n\cdot x+t n\cdot y\) with \(n=(c,s)\) and
\(csrt\ne0\). Use the notation \(z,w,m,n_0\) for the clean
\(B\) forms, with pair ratios \(\sigma,-\sigma,\rho,-\rho\)
after the common right rotation. The four effective
\(B\) readouts after merging the homogeneous \(z\) contributions
are
\[
 S+i e,\quad S-i e,\quad T+j e,\quad T-j e,
 \qquad j=-(\sigma/\rho)i .
\]
The unmerged \(z\) readout is therefore \(S+(i-\kappa)e\),
and the receiving pair's actual weight difference along \(e\)
is \(2i-\kappa\). Put \(q=\sigma/\rho\).
The polynomial \(f=z^2-w^2-q(m^2-n_0^2)\) in the homogeneous
forms is pure and has zero constant. Write \(f=\mu h\),
where \(\mu\ne0\). The \(A\) fundamental equation reads
\(2dh+if=0\).

The off-diagonal rank is \(30\) as in the zero projected
column calculation. In the full cross-null kernel, the
projected \(S,T\), and constant channels contribute
\(13,14,15\) ranks. In \(S\) there are nine directions
from the clean pair and the constant, one from the other
pair's square, and three \(A\) mixed ranks. In \(T\) the
clean pair gives nine, the functions \(z,z^2\) supply two
more from their linear and nonradial restrictions to the
pair zero plane, and the \(A\) mixed ranks give three.
The constant channel has nine additive and six diagonal
mixed ranks. The scalar square span contains \(1,z,z^2\)
from the constant unit, the clean \(z\) square and
\((z+b)^2\). This also recovers the pure \(A\)-fundamental
function \(f\) by the effective \(B\) mixed-null combination.
The projected \(A\) quotient therefore has 14 ranks.
In addition to the earlier 13 (nine own directions, one
from the third square, and three \(B\) mixed ranks), it
has the pure \(f=\mu h\) direction outside the principal
mean plane. If a term in the third square were used to
produce this purely linear function, its nonradial
quadratic restriction to the principal zero plane
could not be canceled. Thus the total projected cross-null
count is \(56\).

On \(I\), the output squares give nine ranks, the third
unit's own affine variations give three more, and the
principal syzygy gives \(PQ\) as a thirteenth direction.
Call this supported subspace \(\mathcal A\).
These counts use the \(h=0\) quadratic restriction
calculation from the split-pair proof. Here the scalar
square intersection with the \(A\) sector is
\(\operatorname{span}\{1,z,P^2,Q^2,(h+d)^2,h\}\).
The pure \(A\)-fundamental intersection of \(\mathcal A\)
is exactly \(\mathbb R h\), by the same restriction
calculation. All \(\mathcal A\) directions have zero \(B\)
mixed skew. We next exhibit three further supported
cross-null ranks in all cases.

### Three additional supported ranks

If \(d=0\), the earlier thirteen directions contain the
whole homogeneous \(A\) quadratic and constant sector.
The extra input variations \((z+b)g\), with \(g\) homogeneous
in the \(B\) harmonics, may then be counted after removing
\(bg\), which is an \(A\)-doubled function. The resulting
\(z g\) gives three new directions modulo
\(1,z^2,w^2,m^2,n_0^2\). On \(z=0\) the restrictions of
\(w^2,m^2,n_0^2\) and both radial forms are independent,
as in the earlier rank-four slot-landing calculation.
This restriction argument uses the independent reflected
pair maps, and still applies at mixed rank three.
The only pure \(A\) fundamental in the earlier supported
space is \(h=\mu^{-1}f\), which is already in the five
homogeneous \(B\) square and constant directions.
Thus the three additional directions remain independent
modulo \(\mathcal A\).

If \(d\ne0\), then \(i\) and \(j\) are nonzero.
The extra input variation in direction \(w\) gives a
nonzero \(B\) mixed-skew coordinate. Define \(G_z,G_m\)
as the pure radial functions of the two \(B\) pairs.
For example \(G_z=z(z_L-z_R)\) modulo constants,
and \(G_m=m(m_L-m_R)\) modulo constants.
The nonreceiving radial variation gives \(G_m\) on \(I\)
since \(j\ne0\). It lies outside \(\mathbb R h\):
its left code is the second-pair doubled axis, which
is not parallel to the left code of \(f\).
The two radial functions satisfy
\[
 2(G_z-qG_m)=f_L-f_R=\mu(h_L-h_R).
\]
This follows by writing each radial function as one half
of the difference between the left and right pure
doubled contributions of its pair difference. In
particular \(G_z,G_m,h\) are independent, since \(G_m\)
has left code independent of that of \(h_L\).
If \(2i-\kappa\ne0\), the receiving clean radial variation
gives \(G_z\) on \(I\), so the two radial directions and
the extra skew direction complete the count.

It remains to obtain the third rank when \(2i=\kappa\).
An \(A\) principal radial variation gives the scalar
function \(G_A=x_1^2-r^2y_1^2\) on \(I\), up to constants.
The two principal radial functions are opposite modulo
constants and their readout difference is
\(-(t/r)e\ne0\). If \(G_A\) is independent of
\(\mathcal A+\mathbb R G_m\), it provides the required
rank in addition to \(G_m\) and the skew direction.

Otherwise count modulo \(\mathcal A+\mathbb R G_m\).
Let \(D_L,D_R\) be the actual pure left and right doubled
terms of \(A\) on \(e\), and set \(\Delta=D_L-D_R\).
Modulo constants,
\[
 \Delta=(h_L^2-h_R^2)
 -\frac{t}{2r}\big((x_1^2-r^2y_1^2)-(x_2^2-r^2y_2^2)\big).
\]
The bracket is \(2G_A\) modulo constants. The
third \(A\) variation
\((h+d)(h_L-h_R)\) therefore provides a lift of
\(\Delta\) with linear remainder \(d(h_L-h_R)\),
using \(G_A\) to account for the bracket. With
\(\widetilde z=z_L-z_R\), the \(A\) doubled cancellation
gives \(b\widetilde z=-\Delta/(2\kappa)\) on the grid.
The extra input derivative
\((z+b)\widetilde z\) then gives, after removing the
lift of \(b\widetilde z\),
\[
 G_z+\frac{d}{2\kappa}(h_L-h_R).
\]
Since \(2dh+i\mu h=0\) and \(2i=\kappa\), its residue
modulo \(\mathbb R h+\mathbb R G_m\) is
\((3\mu/8)(h_L-h_R)\), which is nonzero. All these
directions have zero \(B\) mixed skew, so this third
rank is independent of the earlier skew direction.

In every case the supported count is at least sixteen,
and the overall rank is at least \(30+56+16=102\).

### A normal direction at rank 102

Introduce a split-offset parameter \(a\) with
\(b(a)=b+a\), holding the offset difference \(a-b(a)\)
fixed. The two repeated readouts are taken to have
\(S\)-coefficients
\[
 c_1=-b(a)/(a-b(a)),\qquad c_2=a/(a-b(a)).
\]
Their coefficients \(i_1,i_2\) on \(e\) are determined by
\(i_1+i_2=i,\ ai_1+b(a)i_2=\kappa b\). At \(a=0\)
this gives the original readouts and offsets. The quadratic
and fundamental outputs remain fixed, and the constant unit
compensates the change in the constant. This is an analytic
exact curve.

In the two repeated slots take input changes
\(c_2 h_L,-c_1 h_L\), with all input derivatives rescaled
by the common derivative factor of the square. Their
projected \(S\) output is \(c_1c_2(a-b(a))h_L\).
The \(I\) off-diagonal part is a fixed multiple of
\(z_R h_L\), since \(c_2i_1-c_1i_2=\kappa b/(a-b(a))\).
Cancel it by an opposite-side input variation of the
third \(A\) unit. The resulting image is full cross-null
along the curve and its base image is supported on \(I\).

Let \(L_B=\{z=w=0\}\) in formal \(B\) coordinates.
Use the linear test of the \(S\) channel obtained by
taking the trace-free homogeneous restriction to \(L_B\)
modulo the line of \(F=f|_{L_B}\). This first discards
affine \(B\) terms. The separate restrictions of
\(f_L,f_R\) are independent: in the receiving coordinates
their codes are \(1-q u_0\) and \(1-q^{-1}\overline u_0\),
whose ratio is \(-q^{-1}\overline u_0\), nonreal.
Since \(f=\mu h\), the test therefore detects \(h_L\).
All 56 previously counted cross-null quotient directions
are killed by the test, because the \(S\) directions
from the other pair restrict only along \(F\).
The test is zero on the counted \(I\)-supported space.
Extend it off the full cross-null subspace to annihilate
the 30 chosen independent cross directions by linear
algebra. At rank 102 this defines a normal test for the
full Jacobian.

At the base point the image of the cross-null variation
above can be removed by a combination of the sixteen
counted \(I\)-supported directions, since together the
counts equal 102. Continue their parameter representatives
smoothly along the exact curve. These correcting directions
stay cross-null and have zero derivative under the
\(S\) test. The output-square copies take values in \(I\),
and the \(A\) input variations cannot have an \(S\)
component. Nonreceiving pair variations also have zero
\(S\) component. In the receiving pair, the only
possible \(S\)-quadratic terms of the continued input
representatives are multiples of \(z\) or \(w\), since
the split changes only the offsets and readouts.
Thus they restrict to zero on \(L_B\) throughout the
curve. This applies in particular to the extra-slot
skew and radial variations and to the original receiving
radial variations. Any constant removed in these
representatives is irrelevant to the test. The correction
therefore leaves the tested first derivative unchanged.
It is nonzero because \(c_1c_2(a-b(a))\) has nonzero
derivative at zero and the test detects \(h_L\).

The corrected variation is right-null at the base point.
The exact-deformation normal Hessian argument gives
\(\lambda\ge103/2\) when the rank is 102. Higher rank
gives the bound directly. The rank-three slot landing
with \(f\) not proportional to \(h\) is treated next.

## The rank-three slot landing with \(f\) not proportional to \(h\)

Continue the slot landing in the preceding section, with
\(f\notin\mathbb R h\). The same lower bound
\(\lambda\ge103/2\) holds. In this case rank 101 can occur at
an interior exact fit, so a uniform first-order proof with
rank at least 102 cannot suffice.

### The first-order count and the remaining case

The exact equation \(2dh+if=0\) forces \(d=i=j=0\).
Use the principal \(A\) readouts \(R+a_0e,R-a_0e\),
where \(a_0=-t/(2r)\ne0\), and let
\(\mathcal W_A=\operatorname{span}\{P,Q\}\). The clean
\(B\) readouts are \(S-\kappa e,S,T,T\), and the extra
\(z+b\) readout is \(\kappa e\). These are actual readouts,
so all \(I\)-coefficients cancel in their homogeneous
\(B\) quadratic terms. Denote by \(\mathcal Q_A\) the
nine-dimensional space of evaluated homogeneous \(A\)
quadratic functions and constants.

Let \(L_B=\{z=w=0\}\) be the receiving pair zero plane
and let \(F\ne0\) be the trace-free homogeneous
restriction of \(f\) to \(L_B\). Define the hyperplane
\(\mathcal K\) in the four-dimensional \(A\)-fundamental
space by
\[
 \mathcal K
 =\{g:\operatorname{tf}(g|_{L_B})\in\mathbb R F\}.
\]
Here \(g\) is represented as a doubled \(B\) function via
the order-five alias. The radial identities do not change
its trace-free restriction. Define also
\[
 P_*=\big[z_Lh_L-z_Rh_R\big]_{\text{\(A\) fundamental}},
 \qquad X_*=P_*+b h_L .
\]

The off-diagonal projection has rank 30. There are 32
opposite-orbit input directions, so its kernel on those
directions is two-dimensional. After cancellation of
their mixed terms these kernel variations are supported
on \(I\) and have \(A\)-fundamental parts proportional
to \(X_*\) and \(bh-X_*\), respectively. For example use
\(h_L\) on the left input of the extra unit and
\(-\kappa z_R\) on the right input of the third \(A\)
unit. Their image is
\(\kappa e(z_Lh_L-z_Rh_R+b h_L)\), which is pure on
the grid.

The projected counts in the full cross-null kernel are
\[
 \begin{array}{c|rrrr}
 \text{channel}&R&S&T&\text{constant}\\ \hline
 \text{rank}&13+\mathbf 1_{\{f\notin\mathcal W_A\}}&13&14&15 .
 \end{array}
\]
To verify equality, in \(R\) the \(B\) diagonal mixed
block gives three, and the own homogeneous quadratic
and constant sector has rank eight: the pair contributes
seven and the third square supplies the only additional
nonradial restriction to \(P=Q=0\). Indeed \(z\) restricts
as a multiple of \(h^2\) modulo the radial form, since
\(A\)'s mixed target restricts radially there. The linear
part is \(\operatorname{span}\{P,Q,f\}\). In \(S\) and \(T\)
the \(A\) diagonal mixed block gives three. Their own
homogeneous quadratic and constant sectors each have
rank eight, with one nonradial restriction from the
other pair. Their linear spaces are \(\operatorname{span}
\{z,w\}\) and \(\operatorname{span}\{m,n_0,z\}\),
respectively. Finally the constant channel has all
nine additive functions and six diagonal mixed
directions. The two opposite-orbit cross-null
variations have zero projected output, so they do not
increase any of these counts.

The sixteen-dimensional supported subspace on \(I\)
available before accounting for \(h,X_*\) is
\[
 \mathcal E=\mathcal Q_A+
 \big(\operatorname{span}\{1,z^2,w^2,m^2,n_0^2\}
                 +z\,\operatorname{Hom}_1(B)\big).
\]
Here \(\operatorname{Hom}_1(B)\) denotes homogeneous
linear forms in the four \(B\) harmonic coordinates.
Indeed, the restrictions of \(P^2,Q^2,z\) and the
radial forms on \(h=0\), together with the \(PQ\)
variation and the third unit's homogeneous input
variations, give the whole \(\mathcal Q_A\) on \(I\).
The extra slot provides \(z\,\operatorname{Hom}_1(B)\)
after removing its \(b\,\operatorname{Hom}_1(B)\)
terms in \(\mathcal Q_A\). The homogeneous \(B\) summand
has dimension eight: the restriction calculation on
\(z=0\) adds three over the four squares and constant.
Its mixed projection has rank four since the extra
\(zw\) direction supplies the skew. Its pure
\(A\)-fundamental part is therefore exactly \(\mathcal K\),
of dimension three. Indeed every such pure member
restricts along \(F\), since \(z\) and \(w\) vanish
on \(L_B\) and the other-pair squares supply a single
trace-free restriction. The two summands of \(\mathcal E\)
share only the constant.

The supported \(I\) image also contains \(h\) from the
third offset and \(X_*\) from the opposite-orbit
variation after removing its \(A\) quadratic part.
If \(f=\alpha P+\beta Q\) belongs to \(\mathcal W_A\),
it additionally contains
\(f^\sharp=\alpha P-\beta Q\).
This follows by subtracting the \(B\) square copy of
\(R f\) from the two principal \(A\) offset variations
with \(R\) coefficients \(f\). Their difference is
\(a_0e f^\sharp\).

These exhaust the supported image modulo \(\mathcal E\).
The \(I\)-valued square directions are in \(\mathcal E\).
For the own-orbit \(B\) inputs, the \(I\) component has form
\(-\kappa z g_z+\kappa(z+b)g_{\rm extra}\), which also lies
in \(\mathcal E\). The own-orbit \(A\) homogeneous pieces
lie in \(\mathcal Q_A\), while their linear \(I\) term is
\(a_0(P L_{P,0}-Q L_{Q,0})+h L_{h,0}\), with the
constant parts \(L_{j,0}\) of the affine inputs.
Zero \(R\) output forces
\(P L_{P,0}+Q L_{Q,0}\in\mathbb R f\).
Thus the additional linear span is contained in
\(\operatorname{span}\{h,f^\sharp\}\) if \(f\in\mathcal W_A\),
and in \(\mathbb R h\) otherwise.
This proves in particular that rank 101 is equivalent to
\[
 f\in\mathcal W_A,\qquad h,X_*,f^\sharp\in\mathcal K.
 \tag{*}
\]

In \((*)\), \(f\) is proportional to one principal form.
Indeed in the compatible \(A\) complex axes the two codes
of \(f\) are \(\xi,r\bar\xi\), where
\(\xi=\alpha+\mathrm i\beta\). The codes of \(f^\sharp\)
are \(\bar\xi,r\xi\). Under the alias and the reflection
of the \(B\) zero plane, the ratios between the
restrictions become the common multiplier
\(\xi/\bar\xi\) on both sides. Thus the restriction
of \(f^\sharp\) is \((\xi/\bar\xi)F\). As \(F\ne0\),
membership in \(\mathcal K\) forces \(\alpha\beta=0\).
Exchange the principal labels if necessary so that
\(f\) is proportional to \(P\).

### Rank 102 cases

We describe the two scalar normal tests used below.
The \(R\)-test is any linear test on the \(R\)-channel
\(A\) fundamentals modulo \(\mathcal W_A\) and
\(\mathbb R f\), extended to eliminate the \(R\)
off-diagonal range by the principal opposite-orbit
directions. In particular it ignores the other
output channels. When \(f\in\mathcal W_A\) it can
detect the derivative of \(f\) under a change of
the nonreceiving ratio \(\rho\). Indeed
\(\|f_R\|/\|f_L\|=|\sigma\rho|\) for the clean
mixed-null doubled codes, and this changes with
\(\rho\), whereas \(\mathcal W_A\) is the graph
of a scaled orthogonal map with fixed magnitude
ratio. Thus \(\dot f\) is outside \(\mathcal W_A\).
The \(I\)-test on the supported cross-null sector
is the quotient by \(\mathcal E\) when the supported
image equals \(\mathcal E\). On the pure \(A\) part
it reads the trace-free restriction to \(L_B\)
modulo \(F\). As needed it extends linearly to
annihilate the other counted Jacobian directions.

All shape variations below are exact deformations.
One may vary the nonreceiving signed ratio \(\rho\)
or angle \(\psi\), keeping \(z,w\) and the \(A\)
shapes fixed. The two independent mixed slices of
the clean quadruple continue to span the target
plane, so their readout basis \(S,T\) is adjusted
smoothly. The two \(e\)-terms on \(z^2\) still
cancel and the constant unit removes the constant
change. One may also vary \(b\) while keeping
\(\kappa b\) fixed and the merged homogeneous
readout unchanged. This requires only a change of
the constant term. Finally, one may rotate all
left \(A\) harmonics by a scalar phase parameter
\(\delta\), and all left \(B\) harmonics by \(2\delta\).
The alias then rotates the \(A\) doubled left term
and \(z_L\) together. Independent left rotations
preserve the symmetric trace-free mixed planes.
Their exact readouts are recomputed in the fixed
target planes, with the extra readout along the
new third \(A\) column \(e\), and the constant
unit again compensates DC.

If \(h\) or \(X_*\) lies outside \(\mathcal K\),
the supported count is already 17. Rank 102
then requires \(f\in\mathcal W_A\). The \(R\)
copy of \(f\) is matched in the quotient by
principal offsets. Subtract their variations
and correct the remaining \(I\) component
using the 17 supported directions obtained
without the \(f^\sharp\) comparison. Under
exact variation of \(\rho\) these \(I\)
representatives can be continued with zero
\(R\) projection: they use \(I\) square copies,
\(A\) own supported inputs, \(B\) extra inputs
and opposite-input cancellation on \(I\).
Consequently the corrected right-null
direction has \(R\)-normal derivative detected
by \(\dot f\) modulo \(\mathcal W_A\).

Now suppose \(h,X_*\in\mathcal K\). If \(h_L\)
lies outside \(\mathcal K\) and the supported
image is \(\mathcal E\), the exact \(b\) variation
gives an \(I\)-normal derivative. Use the first
opposite-input variation above, divide by
\(\kappa\), remove its homogeneous \(A\) terms,
and subtract a smooth representative of the
fixed base function \(X_*\) in \(\mathcal E\).
Along this curve the \(A\) shapes are fixed and
\(\mathcal E\) remains available, because the
\(b\,\operatorname{Hom}_1(B)\) term in the extra
input changes can always be removed in
\(\mathcal Q_A\). The corrected derivative is
\(h_L\), outside \(\mathcal K\).
In rank 102 with \(h_L\notin\mathcal K\) where
\(f^\sharp\) increased the supported image to
17, use instead the split activation from the
preceding section and its \(S\) restriction test.
The base \(X_*\) correction uses only the
sixteen directions in \(\mathcal E\). Along
that curve they have zero derivative under the
\(S\) test for the same reason: any projected
receiving quadratic is divisible by \(z\) or
\(w\), and all correcting directions stay
cross-null. The only coefficient detected is
the derivative of \(c_1c_2(a-b(a))h_L\).

Suppose \(h_L\in\mathcal K\), so also \(h_R\in
\mathcal K\). The third offset variation
gives \(eh\); subtract a representative of
\(eh\) from the homogeneous \(B\) space giving
\(\mathcal K\), removing the extra-input affine
\(B\) terms in the homogeneous \(A\) space.
This gives a right-null direction \(U_h\).
If the trace-free restriction of \(h\) to
\(L_B\) is nonzero, vary the nonreceiving shape
so the line \(F\) rotates, with \(L_B\) and
\(h\) fixed. This is possible: up to a common
nonzero real factor the code of \(F\) is
\[
 2-(q+q^{-1})\cos\omega+\mathrm i(q^{-1}-q)\sin\omega,
 \qquad \omega=2\psi .
\]
Its determinant with its angle derivative is
\((q^{-1}-q)(2\cos\omega-q-q^{-1})\), nonzero
if \(q\ne\pm1\) since \(\sin\omega\ne0\).
If \(q=\pm1\) the ratio derivative rotates
the line instead. If \(h\)'s restriction is
zero, use the exact left phase variation
described above. In the moving receiving
coordinates its left restriction picks up
the factor \(\exp(-5\mathrm i\delta)\), by
left phase \(\delta\) on \(A\), phase \(2\delta\)
on \(B\), and the conjugate doubling alias.
Its right restriction is unchanged. Their
base sum is zero, but the left restriction
is nonzero and on \(F\), so the derivative
of their sum exits \(F\).

To apply either test, continue the \(B\)
representative of \(h\) smoothly in the
varying \(\mathcal K\). This is possible
because the homogeneous \(B\) function
space above has constant dimension eight
and its \(B\) mixed projection has constant
rank four. The homogeneous \(A\) corrections
also have constant rank nine. Projected
along \(I\), the pure \(h\) representative
and its correction take values in zero
throughout the curve. Since they agree at
the base, their difference derivative lies
on the base \(I\) even when \(e\) varies.
In the phase case their restrictions agree
at zero at the base, so the derivative
of the changing restriction coordinates
cancels between them. The resulting
derivative is outside the earlier
supported image whenever that image is
\(\mathcal E\). At rank 102 with extra
\(f^\sharp\) the supported image is
the entire 17-dimensional diagonal and
pure sector on \(I\), so a pure \(I\)
test cannot be used. The two-parameter
split activation gives a scalar
higher-order argument here.

Take the exact two-parameter family
with split offset \(a\) and a nonreceiving
shape parameter \(s\) rotating \(F\).
The receiving shapes and \(h_L\) are
fixed, and the rank-102 basis at the
base can be continued along this
family. Its 30 cross variations still
have independent off-diagonal
projections. Continue the quotient
representatives using the same scalar
constructions. In particular the
receiving \(S\) directions still have
trace-free restriction only along
\(F(s)\). Continue the supported
representatives in \(\mathcal E\)
as before, and continue the last
\(f^\sharp\) representative using
the \(A\) offsets and a \(B\) square
copy into \(R\). This last one may
acquire \(R\) along the curve but
has no \(S\) component. Thus the
analytic linear test \(L_S(a,s)\)
of the receiving trace-free
restriction modulo \(F(s)\), extended
to kill the independent cross
directions, annihilates all 102
continued representatives. Smooth
projections in this argument are
analytic, using inverses of matrices
of fixed rank.

Take the opposite-input split
variation as in the preceding
section, with its cross cancellation
and subtraction of an \(\mathcal E\)
representative of its base image.
It is right-null at \((a,s)=(0,0)\).
The exact family's two tangents
vary only own-orbit parameters,
while this right-null direction
has an opposite-orbit input part,
so the three directions are
independent. Parameterize a
three-dimensional analytic slice
\(\Theta(a,s,u)\) with \(u=0\)
the exact family and with the
102 chosen regular residuals
zero identically. This is obtained
by adding the chosen right-null
representative times \(u\), and
adjusting in the 102 continued
directions by the analytic implicit
function theorem. They are a regular
complement at the base and stay so
near it. Their Jacobian images
are annihilated by \(L_S(a,s)\).
Therefore the scalar residual
\[
 G(a,s,u)=L_S(a,s)F_{\rm res}(\Theta(a,s,u))
\]
vanishes on \(u=0\) and satisfies
\[
 \partial_u G(a,s,0)
     =c_1 c_2(a-b(a))\,L_S(a,s)h_L .
\]
The correcting terms, including
those used for the regular
equations, give no extra term
in this identity. The coefficient
\(c_1 c_2(a-b(a))\) has a simple
zero in \(a\). The second factor
can be taken to depend only on
\(s\) when applied to the pure
\(S\) function \(h_L\). It has
a simple zero in \(s\), because
\(h_L\) has nonzero restriction
along the base line \(F\) and
\(F(s)\) rotates. Thus
\(G=uH(a,s,u)\), with \(H|_{u=0}\)
a plane node (a product \(as\)
times a unit). Its complex
singularity exponent is one.
By inversion of adjunction for
the smooth hypersurface \(u=0\),
\(c(G)\ge1\).
[Demailly and Kollár, Theorem 2.5](https://www.numdam.org/article/ASENS_2001_4_34_4_525_0.pdf#page=10)
The potential here is \(\log|H|\),
whose exponential is locally
Lipschitz and whose restriction
is not identically minus infinity.
The restriction and comparison
arguments below transfer this
bound to the entire normal space.
Adding the 102 regular exponents
gives \(\lambda\ge103/2\).

### Two quadratic normal terms at rank 101

At rank 101 condition \((*)\) holds and the
supported image is precisely \(\mathcal E\).
Let \(U_f\) be the right-null variation
formed by the square copy of \(f\) into
\(V_P\) and the compensating \(P\) offset
variation. Here \(f\) is proportional to
\(P\) by \((*)\). Its mixed Hessian entry
under the \(R\)-test in the exact tangent
\(T_\rho\) is nonzero, by the norm-ratio
argument above.

If \(h_L\notin\mathcal K\), take the second
exact tangent \(T_b\) from the \(b\)-shift
and the second right-null direction
\(U_X\) from the opposite-input variation
after subtracting its base \(I\)-image.
Their mixed entry under the \(I\)-test is
nonzero as above. The test on
\((T_b,U_f)\) vanishes because the
homogeneous clean \(B\) shape is fixed
along the \(b\)-shift. The \(R\)-normal
entries on \((T_b,U_f)\) and both
\((T_\rho,U_X),(T_b,U_X)\) are also zero.
For the latter two, use representatives
with image throughout on \(I\).
Furthermore \(R D^2F[U_X,U_X]\) tested
in the pure linear \(A\) quotient is zero.
The correction of the base image in
\(\mathcal E\) uses only square copies into
\(I\), \(B\) extra own inputs, and
homogeneous \(A\) inputs (including any
\(PQ\) syzygy). Thus there is no \(R\)
readout change in \(U_X\). The only
inputs with nonzero original \(R\) readouts
are the two principal \(A\) inputs, whose
increments within \(U_X\) are homogeneous
own-orbit directions. Their square terms
give no pure \(A\)-fundamental or
off-diagonal component in \(R\).

If \(h_L\in\mathcal K\), there is a
more rigid relation among the shapes.
Normalize the first principal form to be
\(P\), with \(f=\mu P\), and use its
left/right frames for the \(A\) harmonic
codes. Let \(\theta\) be the angle of the
third left row, so its left and right
codes in these frames are
\(e^{\mathrm i\theta}\) and
\(t e^{\mathrm i\theta}\). Write
\(u_0=e^{2\mathrm i\psi}\) for the second
\(B\) pair's first-axis code. In the
receiving zero plane the two
separate restrictions \(H_L,H_R\) of
\(h_L,h_R\) have the ratio
\[
 H_R/H_L=-(t/r)q^{-1}e^{2\mathrm i(\theta-\psi)} .
\]
Indeed the restrictions of the two \(f\)
sides have ratio \(-q^{-1}\overline u_0\),
and dividing \(h\)'s physical codes by
\(f\)'s multiplies the left restriction
by \(e^{-\mathrm i\theta}/\mu\) and the
right by \((t/r)e^{\mathrm i\theta}/\mu\).
Since both restrictions are on \(F\),
\(\epsilon=e^{2\mathrm i(\theta-\psi)}=\pm1\).
Write \(k=q\epsilon\). Now \(H_L\) is
proportional to \(e^{-\mathrm i\theta}
-k e^{\mathrm i\theta}\), and
\(F=2-(k+k^{-1})\cos2\theta+
\mathrm i(k^{-1}-k)\sin2\theta\).
Their real determinant, ignoring the
nonzero common scale, is
\[
 (1+k)\sin\theta\big(k+k^{-1}-2\cos2\theta\big).
\]
The last two factors are nonzero because
\(cs\ne0\) and \(|k+k^{-1}|\ge2\).
Thus \(k=-1\) and \(H_R/H_L=t/r\).

The condition \(X_*\in\mathcal K\) now
forces \(P_*\in\mathcal K\). In the
\(A\) principal frames, the \(z\) left
and right codes are proportional to
\(e^{2\mathrm i\theta}-t/r\) and
\(t^2e^{2\mathrm i\theta}-rt\), respectively,
with the same real factor. This follows
from the actual \(A\)-doubled output.
Under same-side multiplication,
the \(A\)-fundamental codes of \(P_*\)
are \(\tfrac12 z_L\overline{h_L}\) and
\(-\tfrac12 z_R\overline{h_R}\).
Relative to \(H_L,H_R\), the imaginary
parts of the restricted multipliers
are proportional, with the same nonzero
factor, to \((t/r)\sin2\theta\) and
\(rt\sin2\theta\), respectively. The
left multiplier is conjugated in the
\(B\)-double representation and the
right one is not, due to the reflection
in \(L_B\). Consequently \(P_*\in
\mathcal K\) forces
\((t/r)+(t/r)rt=0\), or \(rt=-1\).
Since \(|q|=1\) and
\(\sigma=|rt|\) by the ratio of the
\(A\)-doubled sides, one has
\(|\rho|=\sigma=1\). The ratio
\(|f_R/f_L|=|\sigma\rho|=|r|\) then
gives \(|r|=|t|=1,\ t=-r\).
In particular \(H_L+H_R=0\).

Use the second exact tangent \(T_\alpha\)
from left phase rotation, and the second
right-null direction \(U_h\) constructed
above. The \(I\)-test detects their mixed
Hessian entry because the moving
restriction of \(h\) has derivative
\(-5\mathrm i H_L\), outside \(F\).
The \(I\)-entry on \((T_\rho,U_h)\)
is zero since \(h\)'s restriction is
zero and \(L_B\) is fixed on the
nonreceiving ratio curve. The \(R\)-test
kills both entries with \(U_h\): its
continued image stays along the moving
\(e\) and is zero at the base. Its
quadratic self-entry under \(R\) is
zero by the same argument as for
\(U_X\). The construction has only
\(I\) readout variations, own homogeneous
\(A\) inputs to correct the \(A\)
quadratics, and the third \(A\) offset,
which has no \(R\) readout.

### From the two quadratics to the learning coefficient

In either rank-101 case use the two
exact tangents and the two right-null
variations just described. They are
independent by the nonzero transverse
mixed entries. Both normal quadratic
forms vanish on the exact tangent
plane. The \(R\)-quadratic mixed block
has only the nonzero \(T_\rho,U_f\)
entry after changing the other exact
tangent by a multiple of \(T_\rho\).
Its second right-null self-entry is
zero, so the \(R\) quadratic is the
first right-null coordinate times a
linear form with nonzero coefficient
on \(T_\rho\). The \(I\) quadratic
has a nonzero coefficient on the
second tangent times the second
right-null coordinate.

For clarity, in the \(T_b\) case,
absorbing terms divisible by the
appropriate right-null coordinates
into the two tangent coordinates,
and subtracting a multiple of the
first quadratic from the second,
reduces the two quadrics to
\[
 t_1 u_1,\qquad t_2 u_2+\delta_0 u_1^2 .
\]
In the \(T_\alpha\) case the mixed
blocks instead give, after absorbing
terms divisible by \(u_1\) into the
first tangent coordinate,
\[
 t_1u_1,\qquad
 t_2(u_2+\gamma u_1)+\beta_0 t_1u_1+Q(u_1,u_2).
\]
The zero \(I(T_\rho,U_h)\) entry
ensures there is no \(t_1u_2\)
term. Replace \(u_2+\gamma u_1\)
by the second right-null coordinate,
subtract \(\beta_0\) times the first
quadratic and absorb the terms of
\(Q\) divisible by that second
coordinate into \(t_2\). This gives
the same displayed pair. In both
cases the allowed coordinate changes
are invertible on the four-dimensional
slice.

We give the threshold argument with
its normalizations. For an analytic
ideal with generator vector \(g\),
write \(c(g)\) for the complex exponent
defined by integrability of
\(\|g\|^{-2c}\) near the base point.
Use Demailly–Kollár's restriction
inequality (Proposition 2.2),
addition for independent variable
groups (Proposition 2.7), and
lower semicontinuity for the
complex singularity exponent
(Main Theorem 0.2).
[Demailly and Kollár's original paper](https://www.numdam.org/article/ASENS_2001_4_34_4_525_0.pdf)

First, the complex exponent of
\((t_1u_1,t_2u_2+\delta_0u_1^2)\)
is at least two. Rescaling
\(u_1\mapsto s u_1,\ t_1\mapsto t_1/s\)
for \(s\ne0\) gives an equivalent
germ with coefficient \(s^2\delta_0\).
The limit is \((t_1u_1,t_2u_2)\),
of exponent two by addition and the
exponent one of each two-variable
product. Lower semicontinuity
bounds the original exponent below
by that of the limit. Likewise, for
the two analytic normal residuals
\(G\) restricted to the four-dimensional
slice, \(s^{-2}G(s\,\cdot)\) converges
to their quadratic pair on a fixed
small complex neighborhood. The
log norms converge locally in
\(L^1\): they are locally uniformly
bounded above, converge off the
proper zero set of the limiting
tuple and have a nonzero limiting
tuple, so the compactness theorem for
plurisubharmonic functions gives the
same limit for every \(L^1_{\rm loc}\)
subsequence. This makes the
semicontinuity application to a
nonhomogeneous germ explicit.
Nonzero \(s\) preserves its local
exponent. Thus \(c(G)\ge2\) on the
slice, and restriction gives the
same lower bound on the entire
normal space.

Take the 101 independent residual
components as analytic local
coordinates \(z_{\rm reg}\), using
the complexified implicit function
theorem. In these coordinates the
ideal generated by those components
and the two normal residuals is
\[
 (z_{\rm reg},G(0,y)).
\]
Indeed subtracting the restrictions
at \(z_{\rm reg}=0\) changes the
normal residuals only by elements
of the ideal \((z_{\rm reg})\).
Addition gives complex exponent at
least \(101+2=103\), and the full
residual ideal can only increase it.

For the real comparison, principalize
the original real polynomial residual
ideal over \(\mathbb R\). Use a smooth
real algebraic blow-up sequence with
simple normal crossings after base
change to \(\mathbb C\).
[Włodarczyk's principalization theorem 1.0.1](https://www.math.purdue.edu/~wlodarcz/singularities/Resolution.pdf)
In a complex log-resolution chart
the generator norm of the pulled-back
ideal is comparable to
\(\prod_j |w_j|^{N_j}\), and the
complex Jacobian has order \(a_j\)
on the same divisor, allowing \(N_j=0\)
for a Jacobian component.
At a real point, the divisors fixed
by conjugation can be given real
local coordinates. For a conjugate pair
use conjugate coordinates; on the
real locus the pair is \(u+\mathrm iv\),
\(u-\mathrm iv\), with equal
multiplicities \(N_j\) and Jacobian
orders \(a_j\). Such coordinates follow
by choosing local defining functions
and taking their conjugates, symmetrizing
a fixed divisor's defining function
when required. The remaining
coordinates can be completed with
conjugation-invariant coordinates.
The real integral of the squared
loss to exponent \(-\lambda\)
has a fixed-divisor condition
\(2\lambda N_j<a_j+1\).
For a conjugate pair the integrand
factor on the real two-plane is
\(|u+\mathrm iv|^{2a_j-4\lambda N_j}\);
polar integration gives the same
condition. These inequalities hold
for every \(2\lambda<c\), since complex
integrability uses \(cN_j<a_j+1\).
Properness gives a finite cover of
the real preimage of a sufficiently
small compact neighborhood, so the
real learning coefficient is at
least \(c/2\). Here this is \(103/2\).
This comparison uses real
principalization of the residual
ideal and avoids treating real
dimension as complex dimension.

### Exact interior rank-101 witnesses

The rank-101 conditions occur inside
the radius ball. Use frequency \(1\)
for \(A\) and \(2\) for \(B\), with
unit harmonic code \(e^{\mathrm i\gamma}\)
meaning the lookup
\(a\mapsto\Re(e^{\mathrm i\gamma}\zeta^{ka})\).
Take both principal \(A\) axis phases
equal to \(\alpha\) and both \(B\)
receiving axis phases equal to
\(\phi\). In the following two
examples \(r=\sigma=\rho=1\),
\(\theta=\pi/4\), all three \(A\)
offsets vanish, and the only nonzero
\(B\) offset is \(b\) at the extra
slot with readout \(\kappa e\):
\[
 \begin{array}{c|rrrrrr}
 &t&\alpha&\phi&\psi&b&\kappa\\\hline
 1&-1&-3\pi/20&-\pi/20&3\pi/4&1&-1/(2\sqrt2)\\
 2& 1&-\pi/4&\pi/4&\pi/4&-1/\sqrt2&1/2
 \end{array}
\]
The clean \(A\) principal forms and
\(B\) pairs have the reflected
left/right ratios specified above.
The extra homogeneous form is \(z\).
For each mixed target block use
orthogonal output vectors \(C_k,D_k\)
of squared norms \(1/10\), the
coefficients of the diagonal and
off-diagonal trace-free matrices
after removing the square factor two.
This normalization follows from
Fourier orthogonality of the
one-hot target. The \(A\) readouts
are \(C_A-t e/2,C_A+t e/2,e\), with
\(e=2D_A/t\). The \(B\) clean pair
readouts modulo \(I\) are \(S=C_B\)
and \(T=\operatorname{sgn}(\sin
2\psi)D_B\), with full readouts
\(S-\kappa e,S,T,T,\kappa e\)
in the order \(z,w,m,n_0,z+b\).

The mixed tensors reproduce the
two target blocks by construction.
In both rows the \(A\) doubled
side amplitudes on \(e\) are
\(1/\sqrt2\), with the phases of
the respective \(z\) sides.
Since \(2\kappa b=-1/\sqrt2\),
the extra slot cancels their
doubled terms. The \(B\) pure
doubles on \(I\) cancel between
the repeated slots, and the
clean pairs cancel them in the
projected channel. Use a constant
unit of score one with readout
\[
 \tfrac15\mathbf 1-2C_A-2S-2T-(1+\kappa b^2)e.
\]
The DC coefficient of the
one-hot target is \(\mathbf 1/5\),
so this is an exact fit.

In both rows \(f=\sqrt2P\) and
\(F\) is real in the receiving
coordinates. In row 1 the separate
\(h\) restrictions are opposite
and real, and \(P_*=P/2\).
In row 2 they are \(-\mathrm i\)
and \(\mathrm i\); \(P_*=Q/2\)
has restriction \(-\mathrm i/\sqrt2\).
In row 2 the specified offset
therefore gives \(X_*\) with zero
trace-free restriction. This verifies
\((*)\) in both rows and hence
rank exactly 101.

Split each total DC offset evenly
between the two input tables.
The squared norm has input part
\(40+5b^2/2+5/2\). Its output parts
are \(4/5\) in \(A\),
\(2/5+4\kappa^2/5\) in \(B\),
and \(7/5+2(1+\kappa b^2)^2/5\)
for the constant unit. This is
less than 49 in both rows, whereas
\(R_5>7\) by the reference norm
bound in the
[width-nine certificate](WIDTH-NINE-UPPER-BOUND.md#the-exact-point).
The witnesses are consequently strictly interior.

The [independent exact replay](verify_rank_101_slot_landings.py)
constructs the two parameter points from their phase tables in
\(\mathbb Q(\zeta_{40})\). It checks all 125 grid equations at each
point and computes the exact rank of the \(125\times135\)
Jacobian in the invertible Fourier basis using
`DomainMatrix`. The squared norms are
\(963/20-\sqrt2/5\) and \(1887/40\), respectively.
Run the replay from the repository root with SymPy installed.

```sh
python NeuralNetworkResearch/MAIS-O6/verify_rank_101_slot_landings.py
```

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
six preactivation offsets in orbit \(\ell\) are nonzero. The
two-dimensional intersection \(I=E_k\) can still be compatible with
these statements, because the triple's fundamental output lies in
\(I\) as well. The split-pair subcase of the five-unit line branch has
\(\lambda\ge103/2\), as proved below. The other three-unit branches
are outside this lower bound.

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

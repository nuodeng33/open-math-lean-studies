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

This argument leaves the rank-three nonlanding strata with a
zero weight difference or \(\mathcal M(D)=0\), and the rank-three
slot landings. In particular the projected cross-null count
drops from 56 to 55 at a rank-three landing. A bound for all
points on those strata still requires further supported or
normal directions.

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

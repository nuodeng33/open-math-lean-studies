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
\(I\) as well. The local-learning-coefficient comparison remains open.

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
A uniform lower bound past \(205/4\) still requires controlling
the remaining Jacobian contributions, or a substitute transverse
sublevel bound.

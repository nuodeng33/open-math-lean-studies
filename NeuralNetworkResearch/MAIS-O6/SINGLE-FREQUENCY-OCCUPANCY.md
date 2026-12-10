# Nine active neurons are required for single-frequency exact fits at order five

For $p=5$, every exact fit built from single-frequency active neurons has at least nine active neurons. At width nine, this excludes all inactive-unit cases in the [original O6 definition](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O6.md). The individual hidden square tables are then linearly independent. This determines the rank of the output-column derivative block, while the total rank also depends on the input-table derivatives.

Indeed, denote the nine hidden square tables by $h_j$. If $\sum_j t_j h_j=0$ with $t_i\ne0$, replace each output column by $V_j-V_i t_j/t_i$. The resulting model has the same output and $V_i=0$. Its active units remain single-frequency, contradicting the active-count result proved below. The [change of output columns](../Formal/MAISO6SquareProbes.lean) is verified in Lean. Consequently the output-column derivatives alone span a 45-dimensional subspace. With $L$ the nine-dimensional space of additive input tables, the remaining Jacobian rank comes from the images of $V_j\otimes (u'_j+u''_j)L$ after quotienting by the output-column derivative subspace.

## Frequency blocks

The two nonzero real input frequency spaces are denoted by $k$ and $\ell$. Doubling interchanges them up to conjugation at order five. An active unit with at least one nonconstant table has a well-defined orbit, signed left and right real two-vectors $x_j,y_j$, and a scalar constant sum $d_j$. A unit with two constant tables contributes only to the constant term. Inactive units can be discarded without altering the fit.

Denote the two nonconstant target output planes by $E_k,E_\ell$. On the mixed $k\times k$ input block the tensor is complex multiplication in real coordinates, up to a nonzero scale. Thus each scalar output slice is the symmetric trace-free matrix
$$
T(f)=\begin{pmatrix}u&v\\v&-u\end{pmatrix},
$$
in suitable orthonormal coordinates, where $(u,v)$ runs over a real plane when $f$ ranges over output functionals. In particular its two-dimensional plane of slices contains no nonzero rank-one matrix. The same assertion holds in orbit $\ell$. Each orbit therefore requires at least three units with both $x_j,y_j\ne0$.

For an orbit with $h$ units let $s$ be the dimension of the span of their mixed rank-one matrices $x_j y_j^\top$, allowing zero matrices. Let $U$ be the span of the output columns of that orbit. The mixed target image is the corresponding $E$, so $E\subseteq U$ and
$$
\dim U\le h-s+2.
$$
Indeed the linear map given by the output columns has rank two on the $s$-dimensional row space of mixed coordinates in $\mathbb R^h$. If $h=3$ then $s=3$ and $U=E$.

## A clean four-unit block

Suppose an orbit is projected into an output space in which its projected target plane still has dimension two and its pure doubled harmonics vanish. Write the projected columns as $V_j$. With scalar output functional $f$, set $\nu_j=f(V_j)$ and let $Z$ be the matrix with rows $(x_j,y_j)$. The form
$$
Z^\top\operatorname{diag}(\nu) Z
=\begin{pmatrix}\alpha(f)I&T(f)\\T(f)^\top&\beta(f)I\end{pmatrix}
$$
has diagonal scalar blocks because the pure doubled harmonics vanish. Its eigenvalues have even multiplicities because $TT^\top=(u^2+v^2)I$. Its determinant is nonzero for generic $f$. Otherwise the product of the real linear forms $\alpha,\beta$ would equal $u^2+v^2$ identically, which is impossible on any two-dimensional output subspace on which $(u,v)$ is an isomorphism.

If the orbit has at most four units, it must therefore have four, $Z$ is invertible, and the four projected columns are nonzero. By inertia under congruence, for generic $f$ an even number of the four $\nu_j$ are positive. Cross a generic point of any hyperplane $f(V_j)=0$ avoiding the other distinct hyperplanes. Since crossing the hyperplane cannot change this parity, the class of projected output columns on that line has even cardinality. The projected columns span at least two dimensions, so there are exactly two output lines with two units on each. In particular their span has dimension two.

Suppose also that the projected fundamental pure terms vanish. Choose $f$ giving zero on one output line and nonzero on the other. The two surviving terms realize a mixed matrix of rank two because the target plane is exactly the span of these two output lines. Their two left vectors are independent, as are their two right vectors. Vanishing of the left pure fundamental gives $\sum_j\nu_j d_j x_j=0$ on the two units, forcing both $d_j=0$. Repeat with the other output line. Thus all four constants vanish, also before the projection.

## Excluding the smaller occupancies

With at most eight active neurons, the two orbit counts, up to exchange, must be $(3,3),(3,4),(3,5)$ or $(4,4)$. Extra constant units are allowed when the count permits.

### Counts $(3,3)$ and $(3,4)$

In the three-unit orbit $k$, the output columns are in $E_k$. Its doubled harmonics cannot all vanish, by the clean-block lower bound. Project the other orbit into $E_\ell$ along $E_k$ and the constant output direction. Its pure doubled and fundamental terms must vanish, since all pure contributions from orbit $k$ lie in $E_k$ and constant units have no pure terms. The clean-block argument rules out a second three-unit orbit. For a second four-unit orbit it forces every $d_j=0$. This eliminates the only pure contribution in orbit $\ell$'s fundamental input frequency that could cancel the nonzero doubled harmonics from $k$.

### Counts $(3,5)$ with no constant units

Again $U_k=E_k$ and orbit $k$ has a nonzero doubled harmonic with output in $E_k$. The five-unit orbit $\ell$ must supply its canceling fundamental, so $U_\ell\cap E_k$ contains a nonzero vector. Also $U_\ell$ has a vector with nonzero constant output projection because no other unit supplies that component. Hence $\dim U_\ell\ge4$, and the mixed products in orbit $\ell$ have span dimension exactly three by the rank bound.

This span is a hyperplane in the real $2\times2$ matrices containing the mixed target plane of symmetric trace-free matrices. Its annihilator has matrix $\alpha I+\beta J$, with $J$ the quarter-turn and $(\alpha,\beta)\ne0$. For each nonzero $x_j,y_j$, the relation $x_j^\top(\alpha I+\beta J)y_j=0$ makes $y_j$ a scalar multiple of a common rotation of $x_j$. Rotate the right coordinates so that $y_j=r_jx_j$ for these units. Right rotations preserve the mixed target plane.

Project $U_\ell$ along $E_k$ to $E_\ell$ plus the constant output line. The projected output-column map on $\mathbb R^5$ has rank three since it contains the mixed target plane and a vector with nonzero constant projection. Its two-dimensional kernel contains the rows of the complex doubled-harmonic coordinates $x_j^2$, $y_j^2$ and the two rows of $d_j x_j$. Here a two-vector is identified with a complex number for its doubled harmonic. The two real rows of $x_j^2$ span the kernel. Otherwise all nonzero $x_j$ lie in one orthogonal pair of directions, and the mixed products, for which $y_j=r_j x_j$, have span at most two.

Consequently $y_j^2=M x_j^2$ for a real two-dimensional linear map $M$. This handles one-sided units with $x_j=0$, since it forces $y_j=0$. Such a unit is constant and is absent in this occupancy. For $x_j\ne0$ put $r_j=0$ if $y_j=0$. Vanishing of the projected mixed trace means the row $(r_j\|x_j\|^2)_j$ lies in the same kernel. Thus there is a fixed linear functional $L$ such that, for $e_j=x_j^2/\|x_j\|^2$,
$$
r_j=L(e_j),\qquad M e_j = L(e_j)^2 e_j.
$$
The unit vectors $e_j$ lie in at most two projective directions. This follows from the eigenspaces if $M$ is not scalar. If $M$ is scalar, the condition fixes $|L(e_j)|$, which gives at most two directions on the unit circle. The identically zero scalar case is impossible because the mixed target is nonzero. Both directions must contribute nonzero rank to the trace-free mixed target, whose dimension is two. Each direction also must contain both signs of a representative $e$. If only one sign occurred, pure cancellation gives $\sum_j V_j\|x_j\|^2=0$ in that type after projecting. With $r_j=L(e)$ constant in that type its trace-free mixed contribution would vanish as well.

The kernel condition on $d_j x_j$ gives a fixed two-vector $\eta$ on each type such that $d_j x_j=\pm\|x_j\|^2\eta$ according to the sign of $e_j$. Both signs occur, corresponding to orthogonal $x_j$ directions. Hence $\eta=0$, forcing every $d_j=0$. This prevents orbit $\ell$ from canceling the nonzero doubled pure term from orbit $k$.

### Counts $(4,4)$ with no constant units

The combined output spans must satisfy $U_k+U_\ell=\mathbb R^5$, since the exact target spans all output directions. Each has dimension at most three, so $I=U_k\cap U_\ell$ has dimension at most one. At each pure frequency the contribution of one orbit is its fundamental, and that of the other is its doubled harmonic. They sum to zero. Thus each is in $I$. Quotienting the output by $I$ makes both kinds of pure terms vanish in each orbit.

At least one of $E_k,E_\ell$ projects injectively in that quotient because they are disjoint planes and $\dim I\le1$. The corresponding clean four-unit block forces all its $d_j$ to vanish. If both planes project injectively then all constants vanish in both orbits, so all the doubled harmonics must vanish already before quotienting. At least one orbit has $\dim U>2$ to span the full output. This contradicts the clean-block output dimension bound applied before quotienting.

If just one plane projects injectively, take the other orbit. Its doubled harmonics must vanish before quotienting since the first orbit no longer has fundamentals. Also $I$ is a line and both original output spans have dimension three, by the dimension formula for their sum. The clean-block output dimension bound now contradicts the other orbit's original dimension three. This excludes $(4,4)$.

All occupancies below nine are therefore impossible. At width nine the only possible counts of nonconstant and constant units are $(3,5,1),(3,6,0),(4,4,1),(4,5,0)$ up to exchange, and this list states necessity. It does not assert that each type has an exact fit.

# Removing all horizontal characters of history 39 from the sloped flag fields

The geometric application is in [PROJECTED-LOW-ENDS-56 §5](PROJECTED-LOW-ENDS-56.md#5-the-opening-rate-when-a-projected-endpoint-meets-a-wall-of-39). Use the notation of [QUARTIC-MONODROMY](QUARTIC-MONODROMY.md). Work over $\mathbb C$ at a monic centered target of degree 56. Write $h=(N_{54},\ldots,N_5)$, $A=N_4$, $B=N_3$, $k=\overline{\mathbb C(h)}$. The entries in $1,X,X^2$ are independent readouts and can be reinstated as independent variables. For each of the eleven histories
$$
                  32,\ 45,\ 47,\ 48,\ 49,\ 52,\ 53,\ 54,\ 55,\ 56,\ 57
$$
use its quartic $X^4+tX^3$, its intercept $c=B-tA$, and the geometric plane curves over $k$ in $(t,c)$. Allow the finite decorations of these curves supplied by all the flag coordinates, including their normal closures.

**Theorem.** The full ordered splitting field of history 39 over $k(A,B)$ is linearly disjoint from the compositum of all these decorated splitting fields. Its group after adjoining them is still the full $D_8\wr S_m$. This removes the three possible quadratic characters at once. It applies to all the flags, including possible coincidences between their plane curves. It also holds over $\mathbb C(h,A,B)$ before extending the high field, even if arbitrary algebraic data over $\mathbb C(h)$ are adjoined on the sloped side.

We do not assert this for an arbitrary numerical specialization of the high entries. It is a generic field statement, or a statement on a general high slice. In particular, a fixed monic divisor of degree 12 gives $\pi_D N$ over the high field alone. The assertion permits adjoining all such quotient inverses while retaining the full group of 39. A claim that **the quotient groups themselves** retain their full groups after adjoining the sloped fields requires a separate argument about algebraic constants, since these groups have already split over $k$.

## 1. A branch test at a horizontal line

Here is a useful alternative to computing the surviving abelian characters. Suppose that $b\in k$ has the property that $(0,b)$ is not on any of the sloped plane curves. Then at the valuation $B=b$ of $k(A,B)$ the entire sloped splitting compositum is unramified. Indeed the line $c=b-At$ through $(0,b)$ meets each projective curve in distinct smooth points, away from all poles, singularities and the branch values of the finite decorations, for transcendental $A$. Projection from $(0,b)$ to this pencil is a nonconstant separable morphism on the normalization. It is unramified off finitely many pencil members. Any individual forbidden point of the plane curve lies on only one pencil member, and the points at infinity are covered by the same argument. Thus the intersection points and every decorated lift are unramified at the generic member, also in the normal closure. Equivalently one can pass to a strict henselization and use the simple-root test on all these points. No assertion about behavior at singular base points of a pencil is needed here.

The three irreducible horizontal walls we will use are the finite fold $\mathcal F$ of [FOLD-39](FOLD-39.md) and the two label walls $\mathcal D_0,\mathcal D_X$ of [LABEL-WALLS39](LABEL-WALLS39.md). They are hypersurfaces in $(h,B)$ with nonzero $B$ component of the generic conormal. Their generic points project dominantly and generically étale onto $h$. The corresponding inertia elements persist after extending $h$ to $k$. The wall equation has a simple zero in $B$ there and algebraic extension of the high constants is unramified for this valuation. Their normal closure as a group is the full ordered group by those references. We will prove that no generic point $(h,b)$ of any of the three satisfies $(0,b)\in C_h$ for any sloped curve. The test above then implies the theorem, since the intersection of the two Galois fields is Galois and all three inertia classes act trivially there. The ordered group is already full geometrically over $k(B)$ by the affine-line theorem of LABEL-WALLS39. Thus there is no loss from descending the result to the smaller field, with or without additional algebraic high constants on the sloped side.

## 2. A common component would carry the earlier readout spaces

For a sloped history take the closure of its image in $(h,t,c)$ before passing to $k$. Its hypersurface equation is denoted $P(h,t,c)$. Equivalently use one irreducible total-space component dominating the high base. The image has the dimension in QUARTIC-MONODROMY by free motion of the quartic readout, and $P(h,0,c)$ is not identically zero since the slope is not identically zero. If a generic point of one of our walls satisfies the undesired incidence, the wall is an irreducible component of $P(h,0,B)=0$ by dominance and irreducibility. Work at a general complex point $Z$ of that wall, off all the other components, in the 51 coordinates of degrees $3,5,\ldots,54$ modulo $E=\langle1,X,X^2,X^4\rangle$.

There are actual complex flags with $t_i\to0$ and outputs tending to $Z$ in these coordinates. This follows from density of the constructible image in its closure, including when the flag parameters have poles. The fourth-degree entry can first be set to zero by its readout, so the cubic entry is precisely $c_i$. Take nested Grassmann limits of the old readout spaces, projecting away the limiting $E$ only after taking these limits. Each old vector of degree at most 14 taken as a limit of bounded such vectors gives an entire line on the wall. One can add any fixed multiple to the old program's readout. Resetting row four changes row three by a term tending to zero. The limiting line lies in $P(h,0,B)=0$ and therefore in the chosen wall, since it passes through $Z$ on that component alone.

For **45,47,48** we can also use the last operands. Both have degree 28. Normalize one of them by removing its constant and dividing by the norm of its nonconstant part. After taking a subsequence take a nonzero limit $P_*$ of these normalized polynomials. Thus $P_*(0)=0$ and $\deg P_*\le28$, with no promise of retained degree 28. For every old vector $v$ obtained through degree 14 as above, the line in direction $P_* v$ is on the wall as well. Indeed vary the other last operand by the corresponding bounded representative divided by the same norm, compensating for the removed constant with the final readout. Normalize the original last operands to be monic for this argument. All added terms have degree at most 42 and the earlier history and slope are unchanged. These variations apply to arbitrary fixed linear combinations of the indicated vectors. Along each resulting line the limiting earlier flag is the same. In particular we will have an affine space on the wall, not unrelated lines at different base points.

## 3. Removing the low lines

On the fold use its local graph from FOLD-39, and on either label wall use coordinate 23 of the corresponding local inverse from LABEL-WALLS39. Each is a defining function with nonzero cubic derivative. On the space of directions supported in degrees $8,6,5,3$, impose the tangent equation to eliminate degree three. The homogeneous Taylor coefficients of orders two through five in the remaining three variables must vanish on every direction of a line contained in the wall. Multiply each form by all monomials bringing it to degree six. The ranks of these $34$ rows in the $28$-dimensional space of sextics are given in §6. On the fold the rank is 28. On each label wall it is 27, with the true octic line $H$ already a solution. The evaluation vectors for distinct projective points are independent in pairs. Thus there is no such line on the general fold and the only such line on either general label wall is $H$. **No head condition on a competing octic has been used here.**

The third pivot is 6 in histories $32,49,52,53,54,55$, and 5 in $56,57$. Each gives a nonzero direction in degrees $6,5,3$ after passing to the limiting five-dimensional third space containing $E$. In particular loss of the original pivot cannot save any of these histories. In $45,47,48$ the third pivot is 8 with seventh entry $2t_i$ in the monic representative. Reduce that representative at the old pivots $4,2,1,0$. A sequence with unbounded remaining coefficients would give a nonzero limiting direction on $6,5,3$ after normalization. Thus on either surviving label wall the octics remain bounded and converge to its distinguished reduced $H$. The fold case is already excluded. Along every affine variation from §2 the same reasoning applies locally with the same limiting octic, since the line test holds on an open neighborhood in the wall.

## 4. Restricting the fourth direction on a label wall

Use the reduced basis and the corresponding chart for each label wall as in [LABEL-WALLS39 §1](LABEL-WALLS39.md). Write $R$ for the derivative of its inverse, and form two matrices from rows of $R$:
$$
                  M=R_{23,2,3},\qquad C=R_{23,2,3,4,6,7}.
$$
The indices are zero-based and the displayed lists select rows. They correspond to the wall equation, the sixth and fifth entries of the octic, then the reduced twelfth-degree register's entries at $6,5,3$. On variations through degree 42, the first three logarithmic drops are unchanged. Hence once the octic's sixth and fifth entries are fixed, the two original quartic parameters and the octic's cubic entry are fixed by the head identity. The other entries of the reduced twelve down to degree seven are then fixed as well.

In 45 and 47 the fourth product is an eight times a four. In 48 it is an eight times a two. A limiting fourth direction outside the third space can therefore be represented, modulo the old $E$ and octic, by
$$
              J=H(mX^4+xX^2+yX)+aX^6+bX^5+cX^3.                   \tag{1}
$$
In 48 one must have $m=0$. For an explicit verification with changing flags, the fourth direction before taking limits is a linear combination of the products of the reduced octic by the old quartic, $X^2,X$, plus $E_i^2$ where $E_i$ is the actual space after two products. Modulo the third space, $E_i^2$ is generated by $X^6,X^5,X^3$ for large $i$, by its eight pivots and the octic in $E_i^2$. For the eight times two omit the octic times quartic. The resulting six columns, or five in the smaller case, stay independent modulo the old space by their distinct limiting pivots. Taking a projective limit gives (1) even when a monic fourth representative diverges.

By §3 the true octic is fixed on the line in this direction. Thus $MJ=0$. The three entries $a,b,c$ are uniquely determined linearly by $(m,x,y)$ because $M$ on $X^6,X^5,X^3$ is invertible. Use these calibrated representatives without any further reduction at degree eight. They can be obtained by adding old readouts since the limiting $H$ is available. None of their nonzero projective triples represents the zero line modulo the third space.

In fact **$CJ=0$ is necessary**. To prove this let
$$
             \mathcal L=DV+\langle A_{39},B_{39},H\rangle
                                \pmod E .
$$
Here $D$ is the monic twelve used as final multiplier in history 39 and $A_{39},B_{39}$ are its two middle readout columns, in the appropriate label chart. The nine directions are independent by LABEL-WALLS39. All belong to $V^2/E$ of dimension 13, and every variation in $\mathcal L$ fixes the whole prefix and the label coordinate by an exact change of readouts. In particular it is killed by $C$. Inside $V^2/E$, the space spanned by (1) before calibration and by $H$ has dimension seven. Its intersection with $\mathcal L$ has dimension at least three, including $H$. Consequently on the three-dimensional space of calibrated $J$ the matrix $C$ has rank at most one, and the kernel contains a two-plane of true fixed-prefix readout directions. The linear rank is exactly one by §6.

Now impose the second directional derivatives of the three functions defining $M$. Their three quadratic forms in $(m,x,y)$ vanish on that two-plane, so share its linear equation as a factor. The forms have rank three by §6. The three remaining linear factors therefore span all linear forms. Their common projective zero set is exactly the plane's projectivization. This proves $CJ=0$ without any smoothness assumption on the competing flags.

Let $T$ denote the calibrated representative for $(1,d,e)$ with the true quartic parameters $d,e$ of 39. It differs from the true twelve by an old octic and $E$. Choose $J_0$ in $\ker C$ in the calibrated space with $m=0$ and $x\ne0$. These two directions are obtained rationally, as in §6. The required fourth line is now
$$
                              J=a T+b J_0,\qquad (a:b)\in\mathbb P^1.    \tag{2}
$$
For clarity the letters $a,b$ of (2) are new homogeneous coordinates.

## 5. The mixed derivative and a closed incidence

Let $Z_*$ be the limiting seven-dimensional space in $\Pi_{14}$
spanned by the first four products with $1,X$ and one further
pivot at 14. It contains $V_J=\langle E,H,J\rangle$. The precise
parts of the words used here are as follows.

| history | fourth | fifth | sixth | seventh | eighth |
|---|---|---|---|---|---|
|45| $8+4$ | $12+12$ | $12+12\to14$ | $14+14$ | $28+28$ |
|47| $8+4$ | $12+2$ | $14+14$ | $14+14\to26$ | $28+28$ |
|48| $8+2$ | $10+4$ | $14+14$ | $14+14\to24$ | $28+28$ |

The arrows include subtraction of the previous product and all
required higher cancellations, as in [EIGHT-FLAGS §5](EIGHT-FLAGS.md).
In 45 take the sixth register after that subtraction. It lies in
the square of the fourth space because the two products making its
difference both do. In 47 and 48 take the fifth register. The
later cancellation at the seventh product does not restrict varying
one operand of the eighth at a time by any of these earlier columns.
No 14-pivot need survive in the limit. The limiting dimension seven
does survive by taking the limit in the Grassmannian.

For a fixed $J$ define the nine linear functionals on variations $v$
by
$$
                    R_J(v)=\binom{Mv}{(dC[v])J}.                    \tag{3}
$$
Here the derivative is in the target variables along the chosen
local inverse. All rows are extended by zero on $E$. From §2 we may
move on the wall along every column of $Z_*$ or of $P_*Z_*$,
keeping the limiting initial spaces unchanged. Along such a line
near the general point the octic is fixed, so $Mv=0$. At each
of its nearby points one may still move along the same fourth
direction $J$ by changing the old readout. The whole argument of
§4 applies there with this **fixed polynomial** $J$, since the
limiting octic is unchanged. Hence $CJ=0$ all along the line.
Differentiating yields
$$
                R_J(Z_*)=R_J(P_*Z_*)=0.                            \tag{4}
$$
In particular the 28 nonconstant coefficients of $P_*$ are a
nonzero kernel vector of the following $54\times28$ matrix
$$
     \mathscr M(a,b)=
     \big( R_{aT+bJ_0}(X^i q) \big)_{\ q=1,X,X^2,X^4,H,aT+bJ_0,\quad 1\le i\le28}.         \tag{5}
$$
Each $q$ contributes nine rows, and every row is homogeneous in
$(a,b)$, of degree 0 or 1 for the first five blocks and 1 or 2
for the last block.

The square condition also gives the closed rank test
$$
                \dim\big(V_J^2+Z_*\big)\le17,\qquad
                    V_J=\langle E,H,J\rangle .                    \tag{6}
$$
To see this before taking limits, the square of the fourth space has rank at most 17 since its successive square ranks are bounded by $3,5,8,12,17$ starting from the first two inputs. At each gate the new product already lies in the old square. Passing to the limit in the minors above rank 17 gives (6) even at a rank drop. In particular no nonzero residue or preservation of a pivot at the limit of the sloped data is presupposed.

Use the closed incidence cut out by (4), (6) and
$V_J\subset Z_*$ in
$$
 \mathbb P^1\times\mathbb P(X\Pi_{27})\times
                    \operatorname{Gr}(7,\Pi_{14}).
$$
The matrix in (5) is a consequence. All these conditions are
homogeneous subspace or rank conditions. The linear systems and
derivatives making their coefficients are rational in the free
label source parameters with coordinate 23 set to zero. Localize
the integer polynomial ring in those parameters to invert all
denominators and the nonzero minors required for the charts,
calibration and choice of $J_0$. The modular points in §6 belong
to this base. The closed incidence is proper over the base, so
its image is closed. Thus a nonempty geometric generic fiber
would force a nonempty fiber over **each** of these modular
specializations in the corresponding chart.

At either specialization two maximal minors of (5) at $(1,z)$ have
degrees 22 and 27 and gcd $z^3$ over the residue field. The matrix
at $(0,1)$ has full rank. Thus over the algebraic closure of that
field only $(1,0)$ could occur. There (5) has rank 27, and
$D-D(0)$ represents its kernel. At this point $V_J=V$ and
$\dim V^2=17$, so (6) forces
$$
                        Z_*\subset V^2\cap\Pi_{14}.
$$
The right side has dimension 14. On it the combined matrix of
$R_T$ and $v\mapsto R_T(Dv)$ has rank eight. Subtracting $D(0)$
times the first block from the second leaves the rank unchanged.
Consequently (4) would place a seven-space in a six-space.
This excludes every modular point of the incidence over the
algebraic closure. Properness completes the generic exclusion.
No constancy of the gcd after lifting from a finite field has
been assumed.

This exhausts all the tilted histories, including limiting flags
with lost pivots. The horizontal branch test of §1 proves the
theorem.

## 6. Exact arithmetic and reproduction

Run [quartic_wall39.py](quartic_wall39.py) with the modules of
FOLD-39 and LABEL-WALLS39 on the import path. See [the execution record](quartic-wall39-replay.txt). All ranks and
polynomial gcds are over $\mathbb F_{65537}$. The fold point and
its graph jet through order five are those of
[fold_plane39.py](fold_plane39.py). For the two other charts take
the vector $a$ of [CRITICAL-39 §2](CRITICAL-39.md) with entry 23 replaced by zero.
The rank tests for the octic lines are nonvanishing of minors
on the corresponding source divisors. The modular fold is an
ordinary fold, so the determinant has nonzero derivative along
its kernel. It therefore lifts at a simple zero to characteristic
zero. Irreducibility in CRITICAL-39 makes the nonvanishing generic.
For each label chart the source divisor is a coordinate hyperplane.
The true octic supplies the upper bound 27 in characteristic zero.
Use [label_walls39.py](label_walls39.py) for the polynomial chart
$s\Phi$, with $s=1$ on the first chart and $s=2z_{22}$ on the second.

For the octic test take the 21 evaluation triples
$(m,x,y)=(1,i,j)$ for $i,j\ge0,\ i+j\le5$, supplying the cubic
coefficient by tangency. Interpolating in $i,j$ and homogenizing
recovers the Taylor forms on **all** triples, including $m=0$.
For the label charts the first inverse coefficient for direction
$v$ is $Rv$. At each order $j=2,\ldots,5$ substitute the inverse
truncated at $j-1$ in $s(\Phi-Z-tv)$ and multiply its order-$j$
residual by $-R/s(z)$. The required wall component is entry 23.
Sixteen samples suffice for the first and second derivatives of
the scaled chart, since its total degree is at most 15. Indeed
$H,T$ have degrees at most one and two, the four inputs of the
middle charts have degree at most two, and $M+z_{22}R$ has
degree at most three. The first product column has degree at most
five, and the cleared second column at most six. Thus $F$ has
degree at most seven, $sG$ at most six and $D$ at most two.
The 68 samples used after truncated series substitution suffice
for degree at most $4\cdot15$.

For $J_0$ write $J(m,x,y)$ for the calibration in §4.
Take $h_1,h_2$ to be the row indexed by source coordinate 4
of $C$ on $J(0,1,0),J(0,0,1)$, respectively. The script uses
$J_0=h_2J(0,1,0)-h_1J(0,0,1)$ with $h_2\ne0$.
For the second derivatives of the inverse use
$$
           (dC[v])J=-C\,D^2\Phi[Rv,RJ].
$$
The script omits the common minus sign on this block. The second
derivative is obtained by polarization of the second Taylor
coefficient of $s\Phi$ and division by $s$. On the second chart
one first subtracts
$2((Rv)_{22}J+(RJ)_{22}v)$ modulo $E$ to differentiate the
denominator correctly. The same method with $M$ gives the
quadrics in §4. The maximal minors of (5) use the two row lists
in the script. The sums of the row degrees are 22 and 27 and
the interpolation uses $z=0,\ldots,27$. For $V^2\cap\Pi_{14}$
start from all 21 pair products in the **actual** basis of $V$
and take the kernel of their rows 15 through 24. The 14 low
directions together with the three distinct higher pivots of
$H^2,HT,T^2$ give the required square rank 17.

| test | fold | $\mathcal D_0$ | $\mathcal D_X$ |
|---|---:|---:|---:|
| degree-six row rank | 28 | 27 | 27 |
| calibration determinant | | 26686 | 50534 |
| calibrated linear rank | | 1 | 1 |
| polarized quadratic rank | | 3 | 3 |
| minor degrees | | 22,27 | 22,27 |
| monic gcd | | $z^3$ | $z^3$ |
| rank at $(0,1)$ | | 28 | 28 |
| rank at $(1,0)$ | | 27 | 27 |
| final restriction rank | | 8 | 8 |

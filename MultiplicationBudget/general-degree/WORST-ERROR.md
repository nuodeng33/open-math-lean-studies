# Worst same-degree approximation with a free choice of history

Throughout, distance is Euclidean in the **ordinary full coefficient
vector** $p=(p_0,\ldots,p_r)$. Use the [MF-25 model](TYPICAL-COST.md).
A translation of the input is a free operation on programs. It is
generally not an isometry of this coefficient space. We do not
make the worst target centered or monic.

## 1. The maximum and the order of play

Take all nonempty histories of at most $m$ products giving exact
degree $r$. One finite convention is to record at each step the
degrees of the two nonconstant operands and the new pivot after
reduction by the old space. Drop gates which do not enlarge the
space. Old pivots remain in the space, so require $r$ to be
among its pivots. The final readout may be any element of exact
degree $r$. Use unordered pairs of operand degrees. A refinement here must
be finite, semialgebraic, preserve all these readouts and be invariant
under invertible affine input changes. Specific history counts use
the original list. Every degree used is at most $2^m$. The
history records discrete degrees, including cancellations. It
does not identify two programs with different coefficients as
having the same real inverse.

Write $\Pi_j=\mathbb R[X]_{\le j}$, $S_h\subset\Pi_r\setminus
\Pi_{r-1}$ for the exact real outputs and $K_h=\overline{S_h}$
in $\Pi_r$. For a nonempty list $J$ put $K_J=\bigcup_{h\in J}K_h$
and define
$$
 e_J(p)=\operatorname{dist}(p,K_J),\quad
 E_J=\max_{\|p\|=1}e_J(p),\qquad E_h=E_{\{h\}} .
$$
The gap in the original question is the complement of $K_J$ in
the exact-degree stratum for the full list. Write $E(m,r)$ for
the full maximum, with $+\infty$ by convention for an empty list.
Then
$$
 E(m,r)=0\iff\tau(r)\le m,\qquad
               d(m)=\max\{r\ge1:E(m,r)=0\}.                         \tag{1}
$$

Indeed every $K_h$ is a closed cone invariant under all nonzero real
scalars, including negative ones. It contains zero. Distance to
each such set is 1-Lipschitz and absolutely homogeneous. Taking
a finite union commutes with taking closures and distance is the
minimum of the individual distances. Thus the maximum on the full
sphere exists and equals the supremum on its dense exact-degree part.
Zero on the sphere is equivalent to $K_J=\Pi_r$. Relative density
in the exact-degree stratum is equivalent to the same condition.
This proves (1) using [the typical-cost theorem](TYPICAL-COST.md).
The sets and functions here are semialgebraic by the coefficient
encoding there, including every zero above $r$. In particular a
failure of exact attainment at an exceptional target need not give
positive error. Intermediate degrees and real parameters have no
extra bounds.

Omitting all nondominant histories preserves the **zero test** if
there is a dominant history. Indeed finitely many semialgebraic
sets of empty interior have nowhere dense union. Such omissions
can change a **positive distance**. For example, in a Euclidean
plane take the cone of slopes in $[-1,1]$ and add the vertical
line. The largest angular distance to the union drops from
$\pi/4$ to $\pi/8$. Use the full list for the game's value unless
a reduced list is explicitly specified. At 44 the reduced list
has one entry, so no strict advantage between dominant histories
is possible there. Within a single history different real inverse
branches remain available.

### Exact test for a strict inequality

Let $c=\min_h E_h$ on the chosen list. Then
$$
 E_J\le c,\qquad E_J<c
 \iff
 \bigcap_{h\in J}\{p\in S^r:e_h(p)\ge c\}=\varnothing .              \tag{2}
$$
For any best single history $h_0$, it suffices to test whether
**each of its worst targets** has strictly smaller error in some
other history. The winning competitor may vary. In fact the set
for $h_0$ on the right is exactly its compact set of maximizers.
If the intersection is empty then the continuous minimum is
strictly less than $c$ at its own maximizer. The converse follows
by evaluating at any common point. In particular, equality requires
every joint maximizer to be a worst target for **every** best
single history. The strict comparison with $E_J=0$ requires
individual open gaps in all histories and no joint open gap.
The presence of several inverses at a regular point proves
neither part of this stronger assertion.

## 2. A compact model retaining every real inverse

In a program with final space $W$ form $V=W\cap\Pi_r$ **before**
passing to a limit. At each fixed dimension take the closure
of the resulting subspaces in the real Grassmannian and call the
finite union of these compact families $\mathcal V_h$.
All choices of real structure, including alternative labels and
real branches, are taken before closure. We have
$$
 K_h=\bigcup_{V\in\mathcal V_h} V,\qquad
 e_J(p)^2=\|p\|^2-\max_{h\in J,\,V\in\mathcal V_h}\|P_Vp\|^2 ,       \tag{3}
$$
where $P_V$ denotes orthogonal projection. In the first formula
a converging output sequence admits a convergent subsequence of
its spaces. Conversely every vector in a limiting space is
approximated by its projections onto the spaces in the sequence.
One can perturb these projected vectors arbitrarily little to make
their leading coefficients nonzero since each prelimit space
contains degree $r$. This proves the first identity. Pythagoras
and compactness prove the second. Taking the intersection after
a Grassmannian limit could admit spurious lower-degree vectors.

Put $B_J=K_J\cap S^r$ and $C_J=\operatorname{conv}(B_J)$. Then
$$
 \rho_J:=\min_{\|p\|=1} h_{C_J}(p)=\sqrt{1-E_J^2},\qquad
 h_{C_J}(p)=\max_{q\in B_J}\langle p,q\rangle.                     \tag{4}
$$
In particular $\rho_J$ is the radius of the largest centered ball
in $C_J$. This follows from (3) by maximizing on each subspace
sphere and intersecting supporting half-spaces. Central symmetry
also allows a largest ball to be centered. A nonempty ordinary
degree history has $\rho_J>0$ since it contains the translates
of a degree-$r$ polynomial. These span $\Pi_r$ by taking derivatives
in the translation parameter, giving distinct degrees $r$ through
zero. No assertion that convexifying the output cone tests
density is involved. The convexification in (4) uses its **unit**
directions.

There is a strict distinction between a fixed history and a
fixed readout space. At $r>m+1$, a single such space has dimension
at most $m+2<r+1$, hence worst error one. Even choosing the
whole program except its final product in advance and then allowing
arbitrary operands in the fixed old space gives worst error one
at the three boundaries. Indeed that family lies in the span
of products of pairs in the old space, of dimension at most
$(m+1)(m+2)/2<r+1$ for $(6,32),(7,44),(8,56)$, since the old
space has dimension at most $m+1$ and contains one. Readouts
and exact cancellations cannot enlarge that span. This comparison
keeps the old space fixed in the original coordinates.

## 3. Where a positive maximum must occur

Specialize to $(m,r)=(6,32),(7,44),(8,56)$. Use either the full
list, the dominant list, or any list containing at least one of
A, B, C at 32, the dominant history at 44 or history 39 at 56.
Each of these distinguished histories has the following properties.

* For every $P\in\Pi_{r-1}$, $P+tX^r$ is attainable for **both**
  signs of every sufficiently small nonzero $t$, by
  [the degree-drop face and axes](BOUNDARY-AXES.md).
* For every $3\le i<r$, every $X^r+aX^i$ is attainable by
  [the active axes](ALL-LINES.md), the free quartic readout
  and the same degree-drop face. For the zero parameter at 32 start from powers at 2, 4, 8, 12,
  form 16, 20 or 24 by multiplying the twelve by the corresponding
  lower power, then multiply by 16, 12 or 8 respectively. At 44 and
  56 use the parallel monomial programs of BOUNDARY-AXES §3.
* Every history in the full list permits arbitrary shifts in
  $\Pi_2$ by the first productive gate. This also holds in its
  closure.

If $E_J>0$, every maximizing $p$ has $p_0=p_1=p_2=0$ and
$p_r\ne0$. The low entries can be deleted with the error unchanged,
and renormalization would strictly increase it if any were nonzero.
All lower targets belong to the closure. In fact
$$
                       E_J<|p_r|\le\sqrt{1-E_J^2}.                 \tag{5}
$$
For the strict inequality apply the first property to $p-p_rX^r$,
with $t$ of the same sign as $p_r$ and smaller magnitude.
The other inequality uses the monomial. For any nearest vector
$z\in K_J$ we have
$$
 z_0=z_1=z_2=0,\qquad |p_r-z_r|\le E_J<|p_r|.
$$
In particular **every** nearest vector has exact degree $r$ and
the same leading sign, even for contacts attained only at infinity
in parameter space. No compactness of the parameters was assumed.

## 4. Unconditional quantitative bounds

Suppose the $r-3$ indices $3,\ldots,r-1$ are covered by $k$ groups
such that $K_J$ contains $X^r$ plus arbitrary coefficients on each
one group at a time. At the maximizer in §3, one group contains at
least $(1-p_r^2)/k$ of the squared coefficient mass. Keep that
group and $p_r$ exactly, deleting everything else. By (5),
$$
 E_J^2\le (1-1/k)(1-p_r^2),\qquad
                       E_J^2<\frac{k-1}{2k-1}\quad(k>1).           \tag{6}
$$
The second bound holds trivially when the maximum is zero as well.
For every listed family one may take $k=r-4$ by grouping $3,4$
and leaving all other indices single. For the full and dominant
lists one obtains the sharper bounds below.

| $r$ | Groups beyond singleton axes | $k$ | Strict upper bound on $E_J^2$ |
|---:|---|---:|---:|
| 32 | all even indices and odd indices through 13 within the lower list | 10 | $9/19$ |
| 44 | $\{3,4,32\},\{6,8\}$ | 38 | $37/75$ |
| 56 | $\{3,4,5\}$ | 51 | $50/101$ |

At 32 use [the even family with a free odd polynomial through 13](../degree32/function-field-abc/B-THIRTEEN-15/README.md)
and the nine remaining odd indices. At 44 use [the 32 and 3 arc](SEVEN-ARC.md)
and [the octic and sextic plane](OCTIC-EDGE.md).
At 56 use [the three-low-entry theorem](LOW-PLANE-56.md).
All estimates use genuine real output families or their closures.
The bounds are not approximations to a claimed nonzero maximum.

[Stronger bounds](WORST-BOUNDS.md) from the covered third-drop
hypersurface are $E^2<3/8$ throughout this table and $E^2<1/3$
for the full lists at 44 and 56. For the geometry of an extremizer
see [the contact theorem](WORST-CONTACT.md) and
[the strict sign restriction](SEVENTH-DROP.md).

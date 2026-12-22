# One spare summand changes the number of necessary strategies

Use the [relative openness rule](INTRINSIC.md) for the computation
$$
       (A_1,\ldots,A_m)\longmapsto \sum_i A_i,\qquad
       A_i=A_i^*,\quad\operatorname{rank} A_i\le1 .
$$
The space of effective inputs has the ordinary product topology. The
matrices are real symmetric or complex Hermitian of order $n\ge2$, regarded
as a real vector space. Zero is allowed in every slot. The whole input
space is contractible. We impose no initial sign labels. This includes
computing a real quadratic form by adding weighted squares of linear
forms. The cost is the number of available summands, with no restriction
on the real weights.

Write $i_+(Y),i_-(Y)$ for the numbers of strictly positive and negative
eigenvalues. By spectral decomposition and rank subadditivity, the minimum
cost of $Y$ is its rank and the closed joint image at budget $m$ is the
rank-at-most-$m$ locus. All closures in this note are Euclidean.

## 1. Exact strategies at every budget

**Theorem 1.** For $2\le m\le n$ the robustly open locus $R_f$ consists
exactly of the tuples with $m$ independent nonzero column directions.
Before permuting the slots it has $2^m$ components. Its distinct closed
outputs, indexed by the resulting number $p$ of positive slots, are
$$
        B_p=\{Y:i_+(Y)\le p,\ i_-(Y)\le m-p\},\qquad 0\le p\le m.
$$
Every one is indispensable to cover the rank-at-most-$m$ locus.
For $m>n$, $R_f$ is connected with full closed output. At $m=1$ the
relative map on effective inputs is the identity on a connected cone.

**Proof.** For a tuple without zeros the signs are locally fixed.
A decomposition with $p$ positive summands has $i_+\le p$, by
restriction to the orthogonal complement of their columns. Similarly
$i_-\le m-p$. If the columns are dependent the sum has rank $r<m$.
Add $m-r$ small eigenvalues in the nullspace, either all positive or
all negative. At least one of these two nearby rank-$m$ signatures
violates the slot bounds. Thus the map is not open there. If there
are zero slots, perturb them to small multiples of an existing atom.
At the all-zero tuple perturb all slots along one common direction.
This gives arbitrarily close dependent tuples without zeros and excludes
the original tuple from the interior of the openness locus.

For independent columns write the sum $X J X^*$, where $J$ is the
diagonal matrix of signs and $X$ has full column rank. The derivative
$Z J X^*+X J Z^*$ supplies every Hermitian perturbation whose block
on $\operatorname{range}(X)^\perp$ vanishes. In orthogonal coordinates
write $X=(U,0)^\top$ in block-column notation with $U$ invertible.
The two block rows of $Z$ can prescribe the Hermitian top block and
the rectangular lower left block independently, by prescribing the
corresponding rows of $ZJU^*$. This is exactly the tangent space of
the rank-$m$ locus by the Schur complement in its invertible leading
block. In a neighborhood within the joint image the rank equals $m$.
Submersion gives openness there, also for the individual atoms since
the continuous column-to-atom map takes nearby frames to nearby
tuples. Independence persists on an open set.

Full column frames are connected for $m<n$, by orthogonalization and
completion to a positive oriented orthonormal basis in the real case,
or a unitary basis in the complex case. At $m=n$ the two real determinant
signs give exactly the same atom tuples by negating a column. Thus each
ordered sign word gives one component. All rank-$m$ outputs with that
signature occur. Completing missing eigenvalues by small ones gives
the stated closed outputs. A rank-$m$ point of each signature is private
to that count, and has a relatively open neighborhood with this property.

For $m>n$ the open set with some $n$ independent nonzero slots is dense
in the whole product and contained in $R_f$, by varying the spanning
slots alone. It is connected. Retain a basis and shrink the other slots
to zero. A spare slot lets one replace $(A,0)$ by
$((1-t)A,\pm t A)$ for $0\le t\le1$. The spanning directions remain
available. With the spare, one can thus move any basis slot, change its
sign, or interchange two occupied slots in three moves. Frames at any
chosen arrangement are connected after passage to the atoms. Every
set between this connected dense subset and its closure is connected.
Finally at $m=1$ the vertex belongs to the open locus because the
target topology is relative. $\square$

At $m=n$, even allowing **any** complete refinement respecting the
continuous changes of [Theorem 1 in INTRINSIC](INTRINSIC.md), at least
$n+1$ strategies are needed for dense coverage. One extra slot connects
enough computations to attain the full closed output with one strategy.
The change holds in both fields. Exact diagonalization alone gives
the image but does not prove this connectivity assertion.

### Raw quadratic-network parameters

There is also a check without collapsing the individual factorizations.
On the unrestricted parameters $(a_j,v_j)\in\mathbb R\times\mathbb F^n$
use the output $\sum a_j v_j v_j^*$. For $2\le m<n$ the same closed outputs
occur. At $m=n$ a structural change occurs. The inactive slot
$a_i=0$, $v_i\ne0$ still stores its direction in this presentation.

**Raw-coordinate qualification.** If the columns $v_i$ are independent,
the coefficients $a_i$ may pass through zero. At a tuple with a zero
coefficient the sum has rank below $m$. If $m<n$, nearby full-rank-$m$
outputs may have ranges staying far from the original column space,
which is continuous near an independent frame. This excludes openness.
If $m=n$ and just one coefficient vanishes, the map is a submersion since
in the column basis the variations of the active columns prescribe
all entries except the one missing diagonal entry, and varying its
coefficient supplies that entry. Thus the **raw** model at $m=n$
joins different signatures. Its closed output per determinant
component is already all matrices, since it contains every independent
frame with all coefficient choices except simultaneous multiple zeros
and their limits. Independent frames with at most one zero coefficient
form a dense subset, with one component for each possible orientation.
Each component includes all nonsingular outputs by changing column
signs. For an independent square frame with two or more coefficients
zero, openness fails. By congruence work at the identity frame with
target $\operatorname{diag}(D,0)$ and $D$ invertible on the active
block, possibly empty. Take an invertible non-diagonal Hermitian
matrix $C$ on the zero block. If
$Y_t=\operatorname{diag}(D,tC)$ had lifts with frames $V_t\to I$,
then $tV_t^*Y_t^{-1}V_t$ would be diagonal, contradicting its limit
$\operatorname{diag}(0,C^{-1})$. Pointwise openness would supply such
lifts along a sequence. Dependent frames are excluded by the same
nearby dependence test as below. This proves that the stated square
frame components really are the components of $R_f$.

At $m>n$ fix any $n$ slots, keep the others at zero and
use the same paths. This already gives a component with full closure.

For $2\le m\le n$, dependent column tuples with zero coefficients can be
perturbed with columns still dependent and all coefficients nonzero
(the zero vectors can be replaced in a fixed subspace of dimension
$m-1$ containing the other columns). If all coefficients are nonzero already, the same dependence test
applies after such a perturbation of any zero vectors. Thus these
tuples fail robust openness.
This completes the raw-coordinate test. For $m=n$ the
effective quotient $(a,v)\mapsto a vv^*$ fails to be open at
$(0,v)$ for $v\ne0$. The orientations stored at zero in the raw
network have mathematical consequences. The effective version models
intermediate rank-one **outputs**, and the raw version retains a free
direction even at zero. A statement of intrinsic advantage must
specify this choice.

**Even a proper connected-fiber quotient can change the answer.** Take
instead the space of pairs $(\ell,A)$ with $\ell$ an *unoriented* line
and $\operatorname{range} A\subseteq\ell$, and project to $A$. The
projection is proper since the projective line space is compact and
the incidence relation closed. The fibers are points off zero and the
entire connected projective space at zero. The product projection of
$m$ such slots has these properties too. Choose a local unit vector
on each line and use a signed weight. At $m=n$ independent lines with
at most one zero weight form a connected subset of the robustly open
locus. Submersion follows as above since the vector lengths can be
absorbed in the weights. Unoriented bases are connected and the
weights can cross zero one at a time. This subset realizes all
nonsingular targets. Thus the fixed error is zero upstairs and strictly
positive downstairs. This gives a proper counterexample to deleting
the openness hypothesis from Theorem 2. At every $2\le m<n$ the
closed strategy outputs still agree by the range argument. In this
range the advantage in finite Schatten norms survives both policies
for information at zero.

### The largest open restriction has just one component

For $2\le m\le n$ use [the presentation minimum](STABLE-CORE.md).
The set $M$ consists exactly of tuples whose **nonzero** atoms
have independent columns. To see necessity, suppose there are $k$
nonzero slots, $p$ of them positive, and rank $r<k$ at the output.
In a neighborhood the $m-k$ extra slots can raise either sign
capacity by at most $m-k$. If the current negative index is less
than $k-p$, adding $m-r$ small positive eigenvalues violates the
positive bound. Otherwise the positive index is less than $p$ and
the reverse choice violates the negative bound. So even pointwise
openness fails.

For sufficiency let the $k$ nonzero columns be independent. Nearby
targets in the joint image decompose spectrally into the $k$ eigenvalues
staying away from zero and a tail with at most $m-k$ small eigenvalues.
The first part is near the original output by continuity of its
separated spectral projection. Use the rank-$k$ submersion to fit it
with atoms near the existing ones. Use eigenatoms for the tail,
padding with zeros. The nonzero columns are still independent since
the spectral subspaces are orthogonal. The construction includes
$k=0$ with empty first part. The restriction to this set is open,
proving the characterization. It contracts to the all-zero tuple by
common multiplication by nonnegative scalars.

Hence every stable menu error is $W_\infty$ here. The robustly open
strategy advantage is meaningful when all neighboring computations
must retain the ability to vary. It can disappear if arbitrary extra
information is permitted. In particular, outside that operational
assumption the following menu laws quantify a sensitivity of the
model. They alone cannot prove an unavoidable gap across presentations.

## 2. Exact error for one strategy and for unrestricted adaptation

Test on the unit sphere for the Schatten $t$-norm
$(\sum_i|\lambda_i|^t)^{1/t}$, $1\le t<\infty$. For $2\le m\le n$,
$$
      W_\infty^t=1-\frac mn,\qquad
      W_1^t=1-\frac{\lfloor m/2\rfloor}{n}.
$$
These use the effective model. In particular $W_\infty=0<W_1$ at
$m=n$. The strict gap at full coverage persists under **every** norm
by [INTRINSIC, Theorem 3](INTRINSIC.md). For $m<n$ the operator norm
already makes both errors one, by testing a scaled identity. For
$m=n$ that norm gives error one for **every** menu omitting a signature,
by testing a diagonal matrix with entries $\pm1$ of that signature.

**Proof.** For distance to $B_p$, retain the largest $p$ positive
eigenvalues and the $m-p$ negative eigenvalues of largest magnitude,
using fewer when a sign runs out. To see optimality take $Z\in B_p$.
The span of the top $i+p$ eigenvectors of $Y$ meets the nonpositive
subspace of $Z$ in dimension at least $i$. Thus
$\lambda_i(Y-Z)\ge\lambda_{i+p}(Y)$ for descending eigenvalues when
the right side is defined. Use this inequality for positive entries
and its counterpart for $-Y,-Z$ for the negative ones. This bounds
every discarded magnitude, separately in each sign, and simultaneous
truncation achieves equality for the list of errors.

With all counts available, retain the $m$ largest magnitudes. Their
$t$-powers account for at least $m/n$ of the mass, with equality on
a flat spectrum. For fixed $p$ at least $\min(p,m-p)$ of the largest
magnitudes fit. A flat one-sign spectrum on the less supplied side
attains this lower guarantee. Optimize $p$. $\square$

For $m=1$ in the effective model both $t$-th powers are $1-1/n$,
and for $m>n$ both vanish. Thus the gap need not be monotone with
budget even for an additive model with nested joint images. At $m=n$
there is just one typical cost on the full matrix space, namely $n$.
Several indispensable strategies at the same cost and several typical
costs are distinct phenomena.

# Real tensors with a binary mode have no nonglobal local minima of the spectral ratio

Let $m\ge n\ge2$ and consider all real tensors of size $m\times n\times2$.
Identify a tensor with a linear map
$T:\mathbb R^2\otimes\mathbb R^n\to\mathbb R^m$, and put
$$
 \|T\|_\sigma=\max_{\|\theta\|=\|v\|=1}\|T(\theta\otimes v)\|.
$$
This is the full injective norm. The squared distance from a Frobenius-unit
tensor to the rank-one cone is $1-\|T\|_\sigma^2$.

**Theorem.** Every local minimum of $\|T\|_\sigma/\|T\|_F$ on the nonzero
tensors is global. The square of the ratio there equals
$$
 \begin{cases}
  1/(2n-1),&m=n\text{ odd},\\
  1/(2n),&\text{otherwise}.
 \end{cases}
 \tag{1}
$$
In particular every locally worst tensor for rank-one approximation has a
continuum of nearest tensors. More precisely, normalize $\|T\|_\sigma=1$.

* Outside the odd square case the local minima are exactly the orthogonal
  multiplications, meaning
  $\|T(\theta\otimes v)\|=\|\theta\|\|v\|$ for all inputs.
* In the odd square case there is a single orbit under orthogonal changes
  of bases. For $\theta=(x,y)$ and $v=(w,u)\in\mathbb R^{n-1}\oplus\mathbb R$
  a representative is
  $$
   T(\theta\otimes v)=((xI+yJ)w,xu),
   \qquad J^t=-J,\quad J^tJ=I.
   \tag{2}
  $$
  Its unit product contacts are given exactly by $yu=0$.

Thus in every case every real binary direction occurs at a contact.

There is also a quantitative local statement. Away from the minimum
one can decrease the ratio by at least a point-dependent positive
constant times the **cube** of the perturbation budget, for every
sufficiently small budget. The exponent is optimal, even in size
$2\times2\times2$. Close to the optimum a dimension-independent
distance bound holds in the other direction. See §§5–6.

### Relation to the global literature

The global numerical ratios are classical or follow immediately from
classical examples. See [Li, Nakatsukasa, Soma and Uschmajew, Eqs. (2.2)–(2.3)
and footnote 1](https://arxiv.org/pdf/1707.02569#page=7), citing
Kong and Meng, *Pacific J. Optim.* **11** (2015), 323–337. The footnote
warns against applying the odd square formula to larger output dimensions.
For $m>n$ and $n$ odd, restrict a complex multiplication on the even
dimension $n+1$ in its second input and embed the output in $\mathbb R^m$.
For even $n$ use complex multiplication directly on $\mathbb R^n$.
Formula (2) attains the odd square value. The general link between
orthogonal tensors and the elementary global lower bound is also part
of the cited work. The point of the argument here is the **local**
assertion including repeated singular values, together with the
description of the contact sets. We make no priority claim about the
numerical ratios.

## 1. Completion by a skew matrix

By homogeneity, a local minimum of the ratio gives, after spectral
normalization, a local maximum of $\|T\|_F^2$ subject to
$\|T\|_\sigma\le1$. Indeed a nearby feasible map with larger Frobenius
norm would have a strictly smaller ratio.

The following completion is the binary case of
[Calderón's theorem on biquadratic forms](https://doi.org/10.1016/0024-3795(73)90052-9).
A feasible map always satisfies
$$
 T^tT\preceq H(K)=\begin{pmatrix} I & K\\ -K&I \end{pmatrix},
 \qquad K^t=-K,\qquad \|K\|_{\rm op}\le1 .
 \tag{3}
$$
Conversely this inequality implies feasibility, since $H(K)$ takes the
value one on all unit product tests.

For clarity, here is a short proof of the needed completion.
Let $\mathcal V$ consist of the matrices $H(K)-I$ for skew $K$,
without a norm bound. The sum of the positive semidefinite cone and
$\mathcal V$ is closed, since the trace of the sum bounds the positive
semidefinite summand in norm. Every element of its dual cone has the form
$$
  \begin{pmatrix}A&B\\B&C\end{pmatrix}\succeq0,\qquad B=B^t .
$$
If $A$ is positive definite, by a common congruence in the two copies
of $\mathbb R^n$ arrange $A=I$ and $B=\operatorname{diag}(b_i)$.
Now $C-B^2\succeq0$. The matrix is a sum of outer products of the
vectors $(e_i,b_i e_i)$ and vectors $(0,w_j)$ from a factorization of
$C-B^2$. These are all product vectors and so remain after undoing the
congruence. For singular $A$ first add $\epsilon I$ and pass to the limit.
Feasibility therefore makes $I-T^tT$ nonnegative on the whole dual cone.
Separation proves (3), where $\|K\|_{\rm op}\le1$ follows from
$H(K)\succeq0$ by the Schur complement.

## 2. A compression of the completed matrix

Factor $H(K)-T^tT$ with $2n$ rows and append these rows to $T$. The
result is an $N\times2n$ matrix of Gram matrix $H(K)$ with $N=m+2n$.
There is an orthogonal $O\in O(N)$ such that
$$
 T=P O\binom{H(K)^{1/2}}{0},
$$
where $P$ selects the first $m$ rows. This follows by extending the
isometry between two sets of columns with equal Gram matrix. In
particular it works at singular $H(K)$. Varying $O,K$ nearby with $K$
a skew contraction gives continuous feasible perturbations. Hence
$$
 \|T\|_F^2=\operatorname{tr}(\Pi\,\widetilde H(K)),\qquad
 \Pi=O^t P^tP O,\qquad \widetilde H(K)=H(K)\oplus0_m
 \tag{4}
$$
is locally maximal under these variations. All small ambient rotations
of the rank-$m$ orthogonal projection $\Pi$ are allowed.

For fixed $K$ this forces $\Pi$ to select the largest $m$ eigenvalues,
with freedom inside a tie. Indeed stationarity under rotations of a
selected unit vector toward an unselected one makes the two subspaces
orthogonal for $\widetilde H(K)$. In eigenbases, rotation toward an
unselected larger eigenvalue would strictly improve (4). In particular
if $m\ge2n$ the value is $2n$ and the proof is finished in that range.

Assume $n\le m<2n$. Write the singular values of $K$ as
$s_1\ge\cdots\ge s_n\ge0$, repeated with multiplicity. The eigenvalues
of $H(K)$ are $1+s_i$ and $1-s_i$ by the singular value decomposition.
The value in (4) must therefore be
$$
             m+\sum_{i=1}^{2n-m}s_i .                              \tag{5}
$$

## 3. Perturbations at ties

If any of the singular values counted in the sum is strictly between
zero and one, select its full multiplicity block in the orthogonal
skew normal form of $K$. Increase that positive value by a common
small amount on all corresponding rotation planes. Both eigenspaces
$1+s$ and $1-s$ stay fixed, and the perturbation stays feasible.
Every $1+s$ direction in this block is selected, since $m\ge n$.
At least one $1-s$ direction is unselected by the choice of the block.
The trace in (4) thus increases at fixed $\Pi$, even if there was a tie
at the selection boundary. This is impossible.

If every counted value is one, (5) gives $2n$ and we are done. In the
remaining case there is a counted zero. Put $a=\dim\ker K$. All
nonzero singular values are counted and equal one. The eigenspace for
eigenvalue one is $E=\ker K\oplus\ker K$ of dimension $2a$. Inside it
the selected subspace has dimension
$$
             h=m-(n-a),\qquad a\le h<2a.
$$
The strict upper bound follows from $n-a<2n-m$. Every sufficiently
small rotation of that $h$-plane within $E$ preserves the value in
(4) at fixed $K$ and remains locally maximizing for the joint problem.

If $a\ge2$, take a nonzero skew map $L$ on $\ker K$ and extend it by
zero. For small real $t$ of either sign, $K+tL$ is a skew contraction,
and the perturbation of $\widetilde H$ is supported on $E$. Thus for
each of those nearby $h$-planes $F$, local maximality forces
$$
    \operatorname{tr}\left(\Pi_F\begin{pmatrix}0&L\\-L&0\end{pmatrix}
                         \right)=0.
$$
A symmetric operator whose compression trace vanishes on an open set
of proper nonzero $h$-planes is zero. Indeed rotate any chosen unit
vector of the central plane toward any perpendicular unit vector.
The first and second derivatives force the mixed entry to vanish and
the two diagonal values to agree. Polarization gives a scalar operator,
and the trace condition makes the scalar zero. This contradicts
$L\ne0$. Consequently $a=1$, $m=n$, and $n$ is odd. The value in
(5) is $2n-1$.

## 4. The equality sets

For spectral norm one, Frobenius norm squared at most $2n$ follows
from testing an orthonormal product basis. Equality forces equality
on every unit product, since any such vector extends to one of these
bases. For odd square size, $K$ is always singular, so the largest
$n$ eigenvalues of the completion sum to at most $2n-1$. These are
global bounds attained by the examples above. This proves the local
to global assertion.

In the odd square equality case, $K$ is an orthogonal skew map on
an $(n-1)$-space and zero on its perpendicular line. Formula (4)
retains its entire eigenvalue-two subspace and one unit eigenvector
in $E=\mathbb R^2\otimes\ker K$. An orthogonal binary change makes
the latter the first coordinate on $E$. Consequently $T^tT$ on
the large block is the Gram matrix of $[I\ J]$ with $J$ orthogonal
skew, and on $E$ it is the first coordinate projection. The cross
blocks vanish. Equal Gram matrices differ by an orthogonal change in
the range, so this gives (2). All orthogonal skew maps in even
dimension are conjugate by orthogonal matrices. The squared deficit
on unit inputs in (2) is $y^2u^2$, giving the stated contact set.
Distinct maximizing product lines give distinct nearest tensors,
since contraction against the first factor recovers the product line.
This completes the qualitative proof.

## 5. An improvement of cubic order is always possible and can be necessary

Let $\mathcal R(T)=\|T\|_\sigma/\|T\|_F$. For every nonzero
nonglobal $T$ there are $c>0$ and $\delta_0>0$ such that for
$0<\delta<\delta_0$ some perturbation satisfies
$$
     \|\Delta T\|_F\le\delta,\qquad
     \mathcal R(T+\Delta T)\le\mathcal R(T)-c\delta^3 .            \tag{6}
$$
The constants may depend on $T$. The same statement in the Frobenius
unit sphere follows by smooth radial normalization, adjusting the
constants.

Use spectral normalization and (4). At fixed $K$, a nonoptimal
projection gives an increase of first or second order by a plane
rotation, as in §2. If it is optimal and a counted singular value is
strictly inside $(0,1)$, the variation in §3 increases the trace to
first order. Otherwise at a nonglobal point the zero block has $a\ge2$
and $0<h<2a$. Write $B$ for the nonzero symmetric perturbation of
$\widetilde H$ arising from $L$ there. Take a unit vector $u$ in
the selected $h$-plane $F$ and $v$ a unit vector in its complement
inside $E$. Rotate $u$ to $u\cos t+v\sin t$ and use $K\pm tL$.
The fixed-$K$ part is constant and the trace change is exactly
$$
 \pm t\left(\operatorname{tr}(\Pi_F B)+2\langle Bu,v\rangle\sin t\cos t
   +(\langle Bv,v\rangle-\langle Bu,u\rangle)\sin^2t\right).
$$
For some pair a displayed coefficient is nonzero by the polarization
argument of §3. Choose the sign for the first nonzero term to give
an increase, of order at most three. In all these variations the
change of $T$ in the lifting formula of §2 is $O(t)$. Indeed the
only nonconstant square roots occur on blocks which are positive
definite at zero, while the singular blocks can be held fixed.
Feasibility and the increase in the squared Frobenius norm now
give (6) by using a small constant multiple of $\delta$ for $t$.

**Sharpness.** Use $T_0=e_1^{\otimes3}+e_2^{\otimes3}$ in size
$2\times2\times2$. The spectral norm is one by Cauchy–Schwarz,
and its ratio $1/\sqrt2$ exceeds the minimum $1/2$. Given any map
within $\delta$ of $T_0$, rescale to spectral norm one. Write $A$
for the resulting tensor. It is still within $O(\delta)$ since
the spectral norm is 1-Lipschitz for the Frobenius metric.
For $i=1,2$ let $v_1,v_2,v_3$ be the three entries of $A$ differing
from $iii$ at just one index, in the corresponding positions. Test
$A$ on the three vectors $e_i+v_j e_{3-i}$ and normalize. Then
$$
       A_{iii}+\sum_j v_j^2+O(\delta^3)
          \le \prod_j\sqrt{1+v_j^2}
          =1+\tfrac12\sum_j v_j^2+O(\delta^4).
$$
The terms with two changed indices have a coefficient $O(\delta)$,
and the term with three has a bounded coefficient. Since the two
diagonal entries are positive, squaring gives
$A_{iii}^2\le 1-\sum_j v_j^2+O(\delta^3)$. The two neighbor
lists partition the other six entries. Hence
$\|A\|_F^2\le2+O(\delta^3)$. No perturbation of the original
size can improve the ratio by more than $O(\delta^3)$. Together
with (6) this gives the exact order of the best possible local
improvement at this point.

One explicit gain at this example uses the involution $J\otimes J$
of the two binary factors, with $J$ a quarter-turn. In their product
basis write $u=(e_{11}+e_{22})/\sqrt2$, $w=(e_{11}-e_{22})/\sqrt2$,
$v=(e_{12}-e_{21})/\sqrt2$. The three eigenvalue signs are $+,-,+$.
Use the two row directions $u$ and $(w+t v)/\sqrt{1+t^2}$, compose
with $(I+tJ\otimes J)^{1/2}$, and undo the fixed output rotation
that sent the two diagonal rows to $u,w$. This gives a feasible
analytic perturbation with squared Frobenius norm exactly
$2+2t^3/(1+t^2)$. The original map occurs at $t=0$.

## 6. Stability at the minimizing set

For spectral norm one let $b_*=2n$ or $2n-1$ according to (1),
and $\eta=b_*-\|T\|_F^2$. Some spectral-norm-one global minimizer
$T_*$ satisfies
$$
  \|T-T_*\|_F^2\le
       \begin{cases}5\eta& b_*=2n,\\24\eta& b_*=2n-1.\end{cases}   \tag{7}
$$

We use two elementary estimates. For positive semidefinite $A,B$,
$$
 \|A^{1/2}-B^{1/2}\|_F^2\le\|A-B\|_* ,
$$
where the right side is the sum of singular values. In an eigenbasis
of $D=A^{1/2}-B^{1/2}$, the diagonal entries of
$A-B=A^{1/2}D+DB^{1/2}$ have magnitudes at least the respective
squares of the eigenvalues of $D$. Sum and use the trace norm bound
on the absolute diagonal sum. Also, given a factor $T$ of $A=T^tT$,
if $\operatorname{rank} B\le m$ one can choose an $m$-row factor
$T_*$ of $B$ with squared distance to $T$ at most the left side.
Indeed the best inner product after a left orthogonal alignment
equals the sum of singular values of the product of one factor
with the transpose of the other, by singular value decomposition.
These nonzero singular values are unchanged by zero padding and
orthogonal alignment of either factor. Hence using square roots
as padded factors cannot improve on that maximum.

For $b_*=2n$, let $r=\max(0,2n-m)$. Trace comparison with (5)
gives $\sum_{i\le r}(1-s_i)\le\eta$ even when the given projection
is not optimal. Round the largest $r$ singular values of $K$ to
one in its skew normal form, completing the last pair if needed.
In the present case $r\le2\lfloor n/2\rfloor$, and zero pairs may
be chosen arbitrarily inside the kernel. The change in the sum
of singular values is at most $2\eta$. The resulting $H_0=H(K_0)$
has rank at most $m$. Its trace norm difference from $H(K)$ is
at most $4\eta$. Meanwhile $H(K)-T^tT$ is positive semidefinite
of trace $\eta$. Apply the estimates above with $B=H_0$ to get
the first bound. The factor of $H_0$ is an orthogonal multiplication.

For odd square size round the first $n-1$ singular values to one,
leaving a kernel line. The trace norm change of $H$ is at most
$2\eta$, since the final singular value was already zero. In (4)
keep $O$ fixed for now. This changes the factor by at most
$\sqrt{2\eta}$ and gives
$\operatorname{tr}(\Pi\widetilde H_0)\ge2n-1-3\eta$.
Split the ambient space into the eigenvalue-two, one and zero
subspaces $U,E,Z$ of the rounded completion. Their first two
dimensions are $n-1,2$. Put
$$
     a=n-1-\operatorname{tr}(\Pi\Pi_U),\qquad
     z=\operatorname{tr}(\Pi\Pi_Z).
$$
Both are nonnegative and $a+z\le3\eta$. Choose a unit
$v\in\operatorname{range}\Pi\cap U^\perp$ by dimension. There
is a unit $v_0\in E$ with $|\langle v,v_0\rangle|^2\ge1-z$,
by projection. Put $\Pi_0=\Pi_U+v_0v_0^t$. Then
$\|\Pi-\Pi_0\|_F^2\le 2(a+z)\le6\eta$. One can select row
frames for these projections differing in squared Frobenius
norm at most $6\eta$, keeping the first frame $PO$ prescribed.
Indeed choose principal bases by the singular value decomposition
of the overlap, use $1-\cos\theta\le\sin^2\theta$ on principal
angles, and undo the common frame change. As
$\|\widetilde H_0\|_{\rm op}=2$, changing the frame adds at most
$\sqrt{12\eta}$ to the factor distance. This rounded compression
has trace $2n-1$ and is a minimizer by §4. Now
$(\sqrt2+\sqrt{12})^2<24$, proving (7).

The exponent of $\eta$ in (7) is optimal uniformly across formats.
For $m=3,n=2$ use $A=(e_1,e_2)$ and the two blocks
$$
               T_\theta=[A,\quad (\cos\theta)A J
                                     +(\sin\theta)e_3 e_1^t] ,
$$
where $e_1$ in the last row factor is two-dimensional and $J$
is a quarter-turn. The cross block $A^tB$ is skew and $B^tB\le I$,
so the spectral norm is one and $\eta=\sin^2\theta$. Any global
minimizer in this normalization has rank at most two as a matrix:
the two singular values of its skew cross block are equal, and
rank at most three of the four-column Gram matrix forces both
to be one. The smallest singular value squared of $T_\theta$
is at least $\sin^2\theta/2$ for small $\theta$, since the mixed
two-dimensional block of $T_\theta T_\theta^t$ has determinant
$\sin^2\theta$ and trace two, and the other eigenvalue is at
least one. The squared distance to rank two is therefore at
least $\eta/2$, proving sharpness of the order.

The [symbolic check](check_binary_mode.py) uses SymPy and verifies
the product identity and cubic trace gain in §5, and the deficit
and two-dimensional block identities in §6. Run
`python -B check_binary_mode.py`. Its [output](check-binary-mode.txt)
checks the sharpness examples. The classification and the upper
estimates use the arguments above.

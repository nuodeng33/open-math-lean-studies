# Recovering parallel layers from a candidate terminal space

We give a backward calculation for real descent **after a complex
candidate space has been found**. The input is a real space in
one of the specified complex histories, at a general point.
We do not need the complex factors, an ordering within a layer, or
a distinguished basis of the space.

At a general degree-108 target the two eleven-product histories
are exhaustive. They have the same last three layers up to the
sizes of the gaps. The full descent test on one proposed terminal
space uses only linear algebra, univariate gcd and real signs. For the degree-128 construction
we also give a **linear spectral recovery** of the second triple.
This works in arbitrary width subject to explicit dimension
conditions. For the first triple a separate [six-dimensional linear system](FIRST-TRIPLE.md)
recovers a cubic. Both triples thus use only rational linear algebra
and signs at the roots of cubics.

The tested programs have a common limitation. Even a perfect decision
on one terminal space is not a decision on the union of all spaces
over the target.

## 1. The backward state

Use [canonical layers](CANONICAL-LAYERS.md) to recover the successive
spaces. For the specified histories one can equivalently truncate a
basis by degree at the **completed** layer cuts: every later pivot
exceeds the preceding layer's largest pivot. Within each increment
keep all its directions together. Free readout uses only the span.
Starting with the first layer, apply the [split-direction test](PARALLEL-COUNTS.md)
at each cut. A successful set of layers can be composed since each
one requires only the given preceding space. A failed forced layer
rules out any real generation of the same space.

To state the general matrix calculations put $V=K+U$, with U the
old positive space, and $B\subset U$ the preceding positive space.
Write $T=U/B$, and choose representatives to use the coordinate
order $(B,T)$. For an increment L in $V^2/V$, solve linear coefficient
equations to lift $z\in L$ to a symmetric matrix Q on the basis of U.
Use the convention $w(X)^TQw(X)$, so a mixed product coefficient is
twice an off-diagonal entry. All lifts are a fixed linear choice plus
$$
           \mathcal N=\{Q:\mu(Q)\in V\}.
$$
Changes in the readout are already included. A genuine complex
product has a representative of rank at most two. A real one must
have at most one positive and one negative eigenvalue.

## 2. Wider layers by one eigenproblem

Take all contractions of $\mathcal N$ on the T coordinates and
let C be the span of their images in U. Suppose $C\subseteq B$.
For $\xi\in T^*$ we obtain a well-defined linear map
$$
       M_\xi:L\longrightarrow U/C,\qquad z\longmapsto Q(z)\xi\bmod C.
$$
Suppose L has dimension b and is generated over the complex numbers
by b general products with independent old inputs at every occurrence.
If
$$
               \dim T\ge3,\qquad \dim(U/C)\ge2b,                  \tag{1}
$$
the following construction recovers all product directions. With
(2) below it also detects real splitting. More generally it suffices that the $2b$ input
vectors are independent modulo C and that their b projected
two-planes in T are distinct and all two-dimensional.

Take three general covectors $\xi,\eta,\zeta$ on T. Quotient $U/C$
further by $M_\xi(L)$ and write $D_\eta,D_\zeta$ for the resulting
maps. They are injective with the same image. Compute
$$
                         E=D_\eta^{-1}D_\zeta
$$
on L, using the inverse on that common image. Its b distinct
eigenlines are exactly the product directions. On every real
eigenline compute the T by T block of Q. This block is independent
of the lift since $C\subseteq B$. It has rank two, and
under (2) the direction splits if and only if a nonsingular
principal two by two minor is negative. Equivalently an indefinite restriction
of rank two is required.

**Proof.** In the generating basis of product directions each
column of $M_\xi$ lies in the corresponding two-dimensional factor
span modulo C. These spans are in direct sum. Taking the first
quotient collapses each to a line. The ratio of the two remaining
columns in that line is
$$
      \frac{(\xi\wedge\zeta)(f_i,g_i)}
           {(\xi\wedge\eta)(f_i,g_i)}
$$
for the two factors $f_i,g_i$ projected to T. The common scalar
arising from the tensor convention cancels. The denominators are
generically nonzero. For distinct factor planes these ratios
generically differ: their intersections with $\ker\xi$ are
distinct lines for general $\xi$, and the ratios evaluate
$\zeta/\eta$ on those lines. This proves the eigenproblem claim
for the proposed basis. Conversely any product direction z
satisfies $\operatorname{rank}(M_\xi z,M_\eta z,M_\zeta z)\le2$.
Since $M_\xi$ is injective, after the quotient the latter two
columns are dependent and z is an eigenvector. This excludes
additional directions, including ones with other operand degrees.

Real splitting implies that the top form is indefinite, since
it has rank two and is a product of distinct real linear forms.
For the converse impose the following additional hypothesis over
**the complex numbers**.
$$
 \text{every nonzero contraction } T^*\to C
 \text{ of a tensor in }\mathcal N\text{ has rank at least three}.
                                                                    \tag{2}
$$
For any rank-two lift the rows meeting the top block already span
the row space. All the columns indexed by the kernel of the top
block therefore vanish. Thus the difference of the cross blocks
of two rank-two lifts annihilates this kernel and has rank at
most two. By (2) that difference is zero. Once those entries agree, the remaining
entries of a rank-two lift are forced by a nonsingular principal
block. Hence a real direction has a real rank-two tensor by
conjugation, with the inertia of its top restriction. This proves
sufficiency under (2). Without (2), the spectral recovery and the
necessity of the sign hold as stated. One must check lifting for
sufficiency, for instance as in §3.

For the second triple at twelve products, $\dim U=9,\dim B=6$.
There is just one relation meeting the T columns, by the
[positive kernel table](CANONICAL-LAYERS.md#4-recovering-the-layers-at-the-algebraic-boundary).
It involves no T by T terms by the 39-pair argument of
[TWELVE-FORWARD](TWELVE-FORWARD.md#3-conditional-dimensions-and-a-reusable-pattern).
Its contraction has rank three by [the rational example](recover_triple.py),
the maximum and hence the generic rank. Thus (1) and (2) apply.
The next single product has the same sign test since the kernel
does not grow when the second triple is added.

The [three checks](recover-triple-replay.txt) recover the second
triple from a changed basis and arbitrary old additions. Replacing
one product $fg$ by $(f^2+g^2)/2$ leaves the three eigenvalues
unchanged but reverses one required sign. A third example exchanges
two directions by conjugation. The eigenvalues alone do not retain
real feasibility.


## 3. A two-dimensional top

For $\dim T=2$ write a lift in blocks
$$
   Q=\begin{pmatrix} C&D\\D^t&A\end{pmatrix}.
$$
Here C denotes an old symmetric block, unrelated to the contraction
space in §2. Suppose that A is fixed by the direction, i.e. that
every ambiguity has zero top square block. Let
$\mathcal N_B=\mathcal N\cap\operatorname{Sym}^2 B$.
On $\det A\ne0$ the product test is
$$
              (\det A) C-D\operatorname{adj}(A)D^t
                           =0\bmod\mathcal N_B .                    \tag{3}
$$
The choice of the cross block must be the **same** in all entries.
This is Schur complementation. The old block is fixed modulo the
old ambiguity once the cross block is chosen. With real entries a
successful completion splits precisely when $\det A<0$.

Apply (3) to the layers immediately after the first pair and,
if present, the second pair in histories I and II. Use the first
pair test of [PARALLEL-COUNTS](PARALLEL-COUNTS.md) before these.
Every ambiguity at a completed layer is the sum of a positive
multiplication kernel vector and an old tensor. Indeed every
positive register except X is a product combination from the
preceding layer. By the [kernel table](CANONICAL-LAYERS.md)
the cross block is fixed except directly after the first pair
in II. In this exceptional case there is just one more relation
and its top block vanishes by the distinct degrees $36,34,32$
above 30. Thus on a monic pencil of directions (3) is a list
of cubics in the pencil coordinate and at most **one** extra
scalar multiplying a known relation. The degrees are total.

Here is why no hidden real choice of that scalar is needed at
a general complex product in II. Let K denote the nonzero
cross shift of the extra relation and H its old block.
At a true product, hold the nonsingular A fixed. The original
D varies freely since the two top vectors of the factors are
independent and their lower parts are free. If a second lift
uses a shift $\lambda\ne0$, subtract the two equations and divide
by $\lambda$. This requires
$$
  DA^{-1}K^t+KA^{-1}D^t= H-\lambda KA^{-1}K^t\bmod\mathcal N_B .
$$
The left side as a linear map of D has rank at least two in this
quotient. Varying one column of $DA^{-1}$ gives, after multiplication
of tensors, $gB$ modulo U for a nonzero column g of K, up to a
factor two. For each degree $j\in\{1,2,4,6,12\}$ of g, at least two
of the sums of j with these same five degrees are distinct outside
$\{1,2,4,6,12,16,18\}$. The right side varies on at most a line.
Consequently the shift cannot occur for a general product. A real
direction therefore has a real lift by conjugation. This proof uses
only one nonzero column, so the rank-two order certificate for K
is more than needed here.

Even the moving case reduces to a **univariate** gcd. Write the
projected residual as $a\lambda^2+b\lambda+c$, where a, b, c are
vectors of degrees at most one, two and three in the pencil
parameter. The vector a is generally nonzero. Indeed the extra
relation has rank-two cross part K by the all-subspaces certificate
of [the layer theorem](CANONICAL-LAYERS.md). If
$K\operatorname{adj}(A)K^t$ vanished modulo $\mathcal N_B$ for
general A, all products from the two-dimensional column space
of K would belong to U. With its two pivot degrees $i<j$ in
$\{1,2,4,6,12\}$ this would require $2i,i+j,2j$ in
$\{1,2,4,6,12,16,18\}$. Only 1, 2, 6 have allowed doubles and
none of their distinct sums is allowed. Also b is generally
independent of a by the rank-at-least-two argument above, after
translating the scalar to a true lift. Translating back only adds
a multiple of a to b. Take two general linear combinations of rows
so that their minor $d=[a,b]$ is nonzero at both true directions,
and let $n=[c,a],\ s=[b,c]$ with the same two rows. Then
$$
                 n^2=ds,\qquad a s+b n+c d=0
$$
are necessary and sufficient where $d\ne0$, with $\lambda=n/d$.
These univariate tests have degrees at most eight and six. A
specific minor can be tried directly since retaining two distinct
guarded roots certifies that both directions were recovered.

All two-product layers tested by (3) have exactly their two complex
directions by [the secant lemma](CANONICAL-LAYERS.md#3-a-uniqueness-test-for-the-product-directions).
The old positive dimension is at least seven, with kernel dimension
at most two. For the same reason all directions to be tested may
be taken monic with invertible top block, since both conditions
hold for each general generating product. For the final single
doubling in the degree-72 charts the scalar ambiguity is absent
and (3) applies directly.

## 4. A one-dimensional top with a lower ambiguity

The relevant old spaces are
$$
 U=S+\langle P\rangle,\qquad S=B+\langle T\rangle,\qquad
 P=(T+a)L \bmod S,\quad a,L\in B .
$$
Here $(\deg T,\deg P)$ is $(8,12)$ or $(12,16)$, and L is monic
quartic. Use this at the equal-head step of A or C, the first
pair at seven products, and the first triple at twelve products.
The positive multiplication kernel on U is zero. All ambiguities
are supported on S by [fixed-space descent](SPACE-DESCENT.md).
The possible T columns of these ambiguities are precisely the
line of the vector $k=(L,0)$ on S in the order $(B,T)$.
Indeed all registers through T other than X are generated in
$B^2$, and a representative of P contributes that line.

Normalize a direction to have coefficient 1 on $P^2$, write
u for its S by P cross column and C for its S block, and put
$$
        R=uu^t-C,\qquad V=R e_T,\qquad p=V_T.
$$
On $p\ne0$ the product test is the single vector equation
$$
          (V+\lambda k)(V+\lambda k)^t-p R=0\bmod\mathcal N .       \tag{4}
$$
In fact the square of the half-difference must have a lift
$DD^t\equiv R$. Its T column is $D_TD=V+\lambda k$ and
$D_T^2=p$. Conversely set $D=(V+\lambda k)/\sqrt p$ and take
the factors $P+u\pm D$ in polynomial coordinates. Real splitting
requires $p>0$ and a real common value of $\lambda$.

Write (4) in quotient coordinates as
$\alpha\lambda^2+\beta\lambda+\gamma=0$. These vector coefficients
have degrees at most $0,2,3$ in the monic direction coordinates.
The fourth-degree part cancels since the quadratic part of R
is the outer square of the linear part of u.
On the general product directions $\alpha,\beta$ are independent.
To see this, $\alpha$ is the class of $L^2$ and the other vector
is twice the class of $L V$. The map $f\mapsto Lf\bmod U$ is
injective on the positive space $E_+=\langle X,X^2,X^4\rangle$
in centered coordinates by the [octic residue guard](SPACE-DESCENT.md#3-six-and-seven-products).
For a true direction V differs from $D_TD$ by a multiple of k.
Holding $D_T\ne0$ fixed, one can vary D freely by $E_+$.
This proves independence generically and makes $\lambda$ rational
in the direction. Eliminate it with two coordinates where
$\alpha_i\beta_j-\alpha_j\beta_i\ne0$. The numerator and denominator
have degrees at most three and two, so the residual degrees after
clearing are at most seven. In particular a real direction needs
only the sign of p on this open. There are zero, one, or two free
direction coordinates, respectively, for the single, pair or
triple. The pair and triple consist of all complex directions
by the secant lemma, here with $(\dim U,q,b)=(5,11,2),(6,16,3)$.

## 5. Implementation and checks

Run `python -B real_layers.py` and `python -B recover_triple.py`
using SymPy with assertions enabled, from this directory. The
function `profile(key,V)` in [real_layers.py](real_layers.py)
takes a rational basis of the full terminal space with the
constant direction implicit. It removes constants, puts the
space in degree echelon form and centers the quartic. Its triples
are the incoming positive dimension, required increment b, and
available real split count k. The initial quartic and octic steps
use the explicit real formulas above. For II the sextic and
twelfth-degree guards are those of [the quintic calculation](PARALLEL-COUNTS.md#3-history-ii-and-a-quintic).
A singleton with just one use of the top register descends by
linear equations. At the last triple-to-singleton step in the
degree-128 chart, take any nonsingular principal two-row block
in the rank-two top restriction, using the last observation of §2.

For (3) and (4) with a pencil the script uses univariate gcd.
It discards zeros of the chosen
denominator and of the sign guard, checks the expected number of
distinct complex directions, and isolates real roots to decide
the sign. For the first triple see [the cubic reduction](FIRST-TRIPLE.md).
For §2 the analogous computation uses the characteristic polynomial and one column of the adjugate. Failed auxiliary
choices can require another minor or projection. Exceptions in
this calculation do not establish nonreachability.

The [replay](real-layers-replay.txt) uses nine original circuits
and eight changes to a conjugate pair at a specified equal-degree
product. Before descent it adds the sum of all the input vectors
to each and reverses the order. The labels of the original
generating directions are not passed to the tests. Each printed
fraction is **available / required**, so a numerator can exceed
the denominator. Under the chart promises a space passes precisely
when all numerators suffice. In the modified cases the indicated
layer fails. These exact checks test the formulas. The mathematical
statements concern general spaces, and a run on an individual
input is conditional on the stated chart and genericity promises.

**Scope.** At six and seven products the candidate histories
are exhaustive over a general target, as are I and II at eleven
by [SYNTHESIS](SYNTHESIS.md). The tests at nine and twelve are
for the specified constructions. The method allows merging
different product bases at a completed space, without retaining
factor labels. Finding a real space passing the tests over a
given general target remains a separate problem.

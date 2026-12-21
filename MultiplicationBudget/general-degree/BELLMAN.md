# Pivot sets and the algebraic degree boundary

Use the MF-25 raw model with arbitrary real linear combinations,
input 1 and $X$, and $m$ nonscalar products. Write $d_{\rm alg}(m)$
for the greatest degree $r$ such that the real coefficient vectors of
outputs of exact degree $r$ satisfy no nonzero rational polynomial
identity. The following table is reproduced in a single dynamic
program [bellman.py](bellman.py), without any prescribed ordering
of operand pairs in the upper bound.

| $m$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| $d_{\rm alg}$ | 2 | 4 | 8 | 12 | 20 | 32 | 44 | 56 | 72 | 88 | 108 |

In particular the eleventh entry has a matching upper obstruction
and a real open set. There is no assertion of real density in the
top degrees. The [automatic search](SYNTHESIS.md) also derives the values without supplying the witness table. The algorithm uses only the current set of positive
degrees as the forward state. It keeps no information about earlier
pairs of input degrees. It is valid at arbitrary budgets, with the
understanding that an unresolved transition is only a necessary
test. All arguments in this file and the default run are independent
of the [optional stronger terminal growth estimate](BELLMAN-JUMP.md).

## 1. One transition

Apply the independent-output argument of KHAN-SIEVE §1 or
ROBUST-GROWTH §1. If a coefficient obstruction fails, a program exists
with $r+1$ algebraically independent output coefficients in a field
of characteristic zero. Indeed impose vanishing of all higher
coefficients and take minimal primes of the resulting rational
polynomial ideal. A rational relation on each component would yield
a single nonzero relation by multiplication. Use the fraction field
of a component with no relation. Delete redundant gates.

Let $V$ denote the span after $k$ gates. Write $D$ for the decreasing
tuple of its $k+1$ positive pivot degrees, including 1, with 0 implicit.
Choose a reduced monic basis $1,Y_d$ of $V$, $d\in D$.
Prices bound the transcendence degree of the reduced coefficients,
or their relative transcendence degree over the preceding space.
The next two factor degrees are $a,b\in D$, $a\ge b$. Subtract the
constant coordinates and normalize to monic, changing the product
by a scalar and an old vector. Write $z$ for the new pivot after
reduction. If $a+b\notin D$, take $z=a+b$. Otherwise take any
missing positive $z<a+b$. For a repeat at the current maximum
$t=a+b=\max D$ having only one decomposition into positive members
of $D$, the product first creating $t$ necessarily had this same
pair. Its difference from the current monic product has degree at
most $\max(a+b',b+a')$ with primes denoting the next smaller old
pivot, possibly zero. This further bounds $z$.

Put $c=\#\{d>a\}+\#\{d>b\}$ in $D$. Let
$$
 C=\{a+d:d\in D,\ d<b,\ a+d>z,\ a+d\notin D\}
   \cup\{b+d:d\in D,\ d<a,\ b+d>z,\ b+d\notin D\}.
$$
The price $2k-\ell$ has the following alternatives, combined by
taking the smallest price.

1. Direct recording costs $z-1-\#\{d\in D:d<z\}$.
2. Normalized factors cost $2k-c-|C|$. At each degree of $C$ in
   descending order a fresh coordinate occurs with multiplier 1.
   If both factors have a new coordinate at that degree choose one
   freely. The reduction multipliers for all higher old pivots are
   already known. This is the union argument of ODD-FRONTIER §3.
3. In item 2, for any $u<z$, put
   $B(u)=\#\{d\in D:b+d\le u\}+\#\{d\in D:a+d\le u\}$.
   Save a further $(B(u)-u+\#\{d\in D:d\le u\})_+$ when $z\le a+b$.
   The counted coordinates affect only rows through $u$, jointly.
   They can be set to zero and the difference recorded in
   $P_u/(V\cap P_u)$. Only low coefficients are affected, so the previously forced high coordinates stay fixed. It suffices to try
   the displayed sums below $z$. They satisfy the strict coordinate
   ranges $d<a$ and $d<b$, respectively.
4. If $a=b$ and $D$ starts $2a,a,h,g$, with
   $2h>\max(z,a+g)$, the price is at most $2k-c-2$.
   Writing the factors as $Y_a+uY_h+L$ and $Y_a+vY_h+M$, with
   $L,M$ of degree at most $g$, the rows $a+h,2h$ determine
   $u+v,uv$ from the known degree-$2a$ monic polynomial.
   Algebraic choices cost no transcendence degree.

## 2. A product-space bound using just D

For $u\ge v$ in $D$ call $(u,v)$ a pair, of weight $u+v$.
Use the componentwise order. Form the following sets of pairs.
$$
 E=\downarrow(a,b),\qquad
 U=E\cup\downarrow\{(u,v):u+v\in D\}.
$$
Here $\downarrow$ includes the element itself. Write $T(A)$ for
the span of $Y_uY_v$ on a pair set $A$. Every previous product,
after removal of constants, is in $T(U)$. Indeed both its inputs
belong to the present space. Their actual leading degrees sum to
a pivot of the present space, since the product itself is in it.
Expanding in today's basis uses only lower pairs. Consequently
$$
 V+T(E)\ \subseteq\ \langle1,X\rangle+T(U).
$$
For a pair set $A$, denote by $A_{>h}$ its pairs of weight $>h$,
counted separately even at equal weights. A bound on
$\dim((V+T(E))/V)$ is
$$
 \rho=\min_{h\ge1}
 \min\{h+|U_{>h}|-|D|,\ h-\#(D\cap[1,h])+|E_{>h}|\}.       \tag{1}
$$
In the first estimate place all low terms in $P_h$ before
subtracting $\dim V=1+|D|$. In the second use $P_h/(V\cap P_h)$
directly. A representative product for each distinct weight of
$E$ strictly above $z$ and outside $D$ is independent modulo
$V+P_z$ by its leading degree. Thus a further price is
$$
 \rho-|\{w>z:w\text{ is a weight in }E,\ w\notin D\}|-1. \tag{2}
$$
The last unit is projectivization of the new direction.
If $z$ is not a weight in $U$, at least one weight strictly
above it must occur twice in $U$, since otherwise no cancellation
in the displayed inclusion can produce that leading degree.

For a multiset $A$ of integer weights sorted as $a_1\le\cdots\le a_N$
write $\partial A=\max_j(j-a_j)$. In (1) the two extrema are
$|U|-\partial U-|D|$ and $|E|-\partial(E\sqcup D)$ where
the notation uses the multisets of weights. This follows by evaluating
$\#\{a_i\le h\}-h$ at its jumps. All relevant weights are positive.
For example $D=(6,4,2,1)$ and $a=b=6$ give price at most five for
$z=12$ by cutting at eight. For $D=(16,8,4,2,1)$ and $a=b=8$,
all previous pairs belong to $E$, so $|U|=10$, and the price
at $z=12$ is at most five. These are the corrections from the
six-product classification and SEVEN-FLAG in a single formula.

## 3. The forward table

The edges are $(D,a,b,z)$ satisfying the tests above, with
successor $D\cup\{z\}$ and length $\ell$ using the best price.
Let $e((1))=0$ and minimize the sum of lengths to each new
state, merging all predecessors. The invariant is
$$
       \operatorname{trdeg} V \ \le\ k(k-1)-e(D)
$$
for actual prefixes that could occur in a counterexample. This
uses only matching degree sets, since each individual price applies
to any old space with those degrees. The possible optimizing prefixes
need not coexist as actual solutions. Merging histories is sound
in the direction of an upper bound.

For a target of degree $r$ at exactly $m$ effective gates the last
new pivot $z$ satisfies $z\le r$ if no shorter program suffices.
When $z>r$ the new direction drops from the output. Also $r$ must
belong to the final degree set, even if already present before
the last step. Put $h=\#\{d>r:d\in D_{\rm end}\}$.
The readout needs at most $m+2-h$ coordinates, so the path loss
$e_{\rm path}$ satisfies
$$
                     e_{\rm path}+h+r\le m^2+1 .                    \tag{3}
$$
Use the loss of each terminal transition separately before merging
its successor. For a list of budgets with strictly increasing
certified lower witnesses $r_m$, take $L_m=r_m+1$.
A counterexample at the smallest offending budget must use exactly
that budget, which justifies testing $z\le r$ there.

Here are safe, optional accelerations used by the default code.
For a fixed future $m$ put $L=L_m$. At a prefix of length $k$ let
$X=\max D$ denote the largest degree for this paragraph. Discard
if $e>m^2+1-L$ or $2^{m-k}X<L$. For $k=m-1$ test the possible
terminal pairs using the following necessary condition. If $a+b\in D$
use $r_*=L$. Otherwise use $r_*=a+b$ when this is at least $L$,
and the smallest old pivot at least $L$ when the sum is smaller.
If none is available the pair cannot work. Require
$$
      e+c+r_*+\#\{d\in D:d>r_*\}\le m^2+1.
$$
The final two terms together are nondecreasing in $r_*$.
This condition is called landing in the script.

The additional growth pruning uses KHAN-SIEVE §2. First dispose
of a possible terminal factor of degree $a>r$. In $p=v+FG$ with
$F$ the monic factor of degree $a$, the old space must have a
pivot $a+b>a$. Thus $F$ needs at most $m-2$ parameters. Taking
$v\bmod F$ leaves at most $m$ coordinates on the old space. Hence
$r\le m(m-1)-1-e_{m-1}$. Here $e_{m-1}\ge e$, and also it is at
least $\min(2,(m-2)_+)$ by the first three gates. Indeed the
second gate loses at least one by direct recording. If its pivot
is 3 it loses two. After pivot 4 a third gate without any factor
loss would have $a=b=4$ and item (2) gives price at most three.
If this high-factor alternative is still possible the default
code simply allows the prefix past the growth test.

Otherwise both terminal factors have degree at most $r$. At any
prefix $i\le m-1$ let $x_i$ denote the largest pivot at most $r$,
$h_i$ the number above $r$, and put
$C_i=2i+2-e_i-2h_i$. Terminal loss is at least $2h_{m-1}$,
so $r\le(m-1)^2+C_{m-1}-h_{m-1}$.
Once $h_i>0$ the quantity $C_i$ cannot increase. Indeed a gain
requires input cost $c\le1$ and creation of a low pivot, yet this
would involve the largest old pivot and create an even larger one.
While $h_i=0$, a gain of two requires doubling the maximum, and
a gain of one increases the maximum by a factor at least $3/2$.
The second largest pivot is at least half the largest, by its first
creation as a new maximum. The first gate simply doubles.
Consequently $x_i^2/2^{C_i}$ is nondecreasing.

For the current prefix let $C=2k+2-e$. A possibility with
$X>r$ requires $X>L$ and $L\le(m-1)^2+C-3$. For $X\le r$ put
$r_*=\max(X,L)$, $n=r_*-(m-1)^2-C$. Require
$r_*\le m^2+1-e$ and, for $n>0$,
$2^n X^2\le r_*^2$. The latter follows by monotonicity since
$r^2/2^r$ decreases for integers $r\ge3$. All these tests are
monotone as the known loss is decreased.

Discard a prefix only if every future budget fails. Its next
transition can be capped by the maximum of $m^2+1-L_m$ over the
remaining possible budgets. In a descending cancellation scan stop
as soon as more distinct forced degrees exceed $z$ than this
remaining allowance after the two input losses. In particular the
table makes no separate search over the target degree.

## 4. A backward test at a possible terminal transition

Use the parallel-product estimate of ODD-FRONTIER §4. A suffix
of length $j$ has maximum factor degree $A$ and minimum new pivot
$Z$. If $A<Z$, every factor is already in the space $V_i$ at
the cut $i=m-j$. In fact adjoining a vector with pivot above $A$
does not change the subspace of degree at most $A$.
For $n=i+1$, $q=\min(2j,n)$ the output modulo $V_i$ is a quadratic
form on its $n$ positive basis vectors of rank at most $q$.
A symmetric matrix of rank $p\le q$ costs at most
$$
 f(n,q)=qn-q(q-1)/2
$$
parameters by recording the rows through an invertible principal
$p$ by $p$ minor and using the Schur complement.

For largest pivots $d>d'$ at the cut, when $d\le r<2d$ subtract
from this price
$$
 \min(q,\ 1+\#\{v\in D_i:v<d,\ d+v>\max(2d',r)\}).
$$
The indicated entries in the first row are forced to be zero by
descending order. A fully zero row saves $q$. Otherwise a nonzero
off-diagonal entry gives a nonsingular principal two by two block
with the leading diagonal zero. Its two rows account for the
displayed zeros, and the remaining Schur complement costs at most
$f(n-2,q-2)$. The necessary condition is that the resulting price
plus $n+1+i(i-1)-e(D_i)$ reach $r+1$.

Carry this test backward over the same degree-set graph. At a proposed
last transition start from its source $D$, $A=a$, $Z=z$, $j=1$,
and remaining allowed loss $K=m^2+1-r-h-\ell_{\rm last}$.
At a cut $Q$ reject if the forward loss exceeds $K$, or the matrix
test for $j\ge2$ fails. If $A\ge Z$, accept the necessary test
immediately since extending the suffix cannot restore $A<Z$.
Otherwise try every predecessor $Q\setminus\{w\}$ present in the
forward table and every legal transition adding $w$. Subtract its
edge length from $K$, take the maximum of the two input bounds and
minimum of the new pivots, and increment $j$. When $j=1$ one can
also reject a penultimate pivot $w>r$ with $w>a+b$, since neither
terminal factor nor the readout can then use it. At a prescribed
depth stop after the matrix check. Every actual counterexample has
a surviving predecessor at every step, by the forward invariant.
No matrix discount is added to the edge losses for the same gates.

## 5. Paired lower witnesses

A word of pairs $(a,b)$ operates on labeled registers $Y_1=X$.
For each pair use fresh coefficients, first the left factor then
the right, each of the form
$$
                  Y_a+\sum_{0<v<a}t_vY_v
$$
over the current labels in increasing order. If $y=a+b$ is new,
store the product as $Y_y$. For a repeat of a previous head pair
whose product was stored at $y$, subtract $Y_y$ and label the result
$z=\max(a+b',b+a')$, requiring a fresh label. This uses just one
new product. The common $Y_aY_b$ term cancels identically and
all registers have degree at most their labels for all parameters.
Thus these same directed edges have a constructive interpretation.
Finally use a free readout of $1$ and the registers.

Let $A=((1,1),(2,2),(4,4))$, $B=A,(8,4)$, $C=B,(12,8)$.
The first six words are the three nonempty prefixes of $A$, then
$B,C,C,(20,12)$ where the last pair is appended to $C$.
In the table a superscript 2 denotes two consecutive uses.

| $m$ | Word | Columns | Rank |
| --- | --- | --- | --- |
| 1–6 | as above | 3,6,11,17,25,35 | 3,5,9,13,21,33 |
| 7 | $B,(12,12)^2,(24,20)$ | 47 | 45 |
| 8 | $B,(12,2),(14,14)^2,(28,28)$ | 60 | 57 |
| 9 | $A,(8,1),(9,9)^2,(18,18)^2,(36,36)$ | 76 | 73 |
| 10 | $(1,1),(2,2),(4,2),(6,2),(8,6),(14,8)^2,(22,22)^2,(44,44)$ | 92 | 89 |
| 11 | $A,(8,1),(9,9)^2,(18,18)^2,(36,36)^2,(72,36)$ | 112 | 109 |

Reset $s=1$ per word. At each draw update $s=48271s\bmod2147483647$
and use $s\bmod p$, where $p=101$ through ten gates and $127$ at
eleven gates. Draw the input weights in the order above and then
the nonconstant readout coordinates in **creation order**, starting
with $X$. Set the constant to zero. Evaluate at the integers
$0,\ldots,r$. Reverse differentiation through a repeated product
must also subtract the adjoint from that of the old product.
These $r+1$ evaluation rows have rank $r+1$ modulo $p$, so some
integer minor is nonzero over the reals. The evaluation map on
$P_r$ is invertible, giving a real open coefficient image and
the asserted algebraic lower bound.

## 6. A reproducible finite check

Run `python -B bellman.py` using ordinary Python 3.9 or newer.
The default run tests all eleven budgets simultaneously. The
numbers of distinct retained degree sets immediately before each
terminal layer are
$$
       1,1,2,6,25,66,282,1272,5234,11970,5239.
$$
After the one-transition tests, including the growth tests, all
surviving terminal transitions above the proposed maxima are in
the following table. These counts are states with a final pair,
new pivot and target degree, not numbers of programs.

| $(m,r)$ | Single transition | Through two final gates | Through three final gates |
| --- | --- | --- | --- |
| $(8,57)$ | 1 | 0 | 0 |
| $(10,89)$ | 18 | 5 | 0 |
| $(10,90)$ | 2 | 0 | 0 |

The first false positive at the level of the maximum therefore occurs
at eight products if the terminal cut is omitted. The two-gate cut
still gives five false positives at ten. This is an obstruction to
reading the first-order price as a sufficiency test. For example
the eight-gate state comes from
$$
   (1,1),(2,2),(4,4),(8,8),(16,16),(32,16),(48,48),(48,48),
$$
with a requested last pivot of 57. The single-edge relaxation loses
seven units in the gate prices and one more on the high readout,
exactly saturating (3). Before the last two gates the maximum is 48 and the
pair of products lies in the same old space. The matrix estimate
already contradicts the required 58 independent output coordinates.

In probe mode pass the exact budget and minimum target as two
arguments. Earlier budgets must be ruled out separately. A state
cap may be specified as a third argument. Reaching the cap aborts
without an upper conclusion. A surviving transition does not
certify realizability. In particular its displayed cheapest prefix
need not be the predecessor that passed the reverse necessary tests.

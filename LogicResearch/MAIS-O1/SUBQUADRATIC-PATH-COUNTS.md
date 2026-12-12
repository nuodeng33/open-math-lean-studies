# O1 — a fixed power saving for joint letters and additive path counts

Use the [finite PA slot assumptions](NEAR-QUADRATIC-CONVERSION.md#2-charging-finite-slots-and-universally-indexed-tests)
and the [joint letter conventions](INDEXED-PARITY-CERTIFICATES.md#1-a-joint-letter-test).
For a fixed directed acyclic graph on $m$ vertices with at most
two children per vertex, let $A_{ij}$ count edges from $i$ to $j$,
including repeated edges. Number children first. For **two
arbitrary input bit vectors** $\lambda,\mu$ consider
\[
                 F(\lambda,\mu)=\lambda^\top(I-A)^{-1}\mu .
                                                                  \tag{1}
\]
This includes paths of length zero.

**Result.** There are Boolean verifiers with auxiliary bits,
total on all inputs and with a unique answer, for (1), using
\[
                         O(m^{39/20})                           \tag{2}
\]
bounded-fan-in gates. Under the stated assumptions the PA proof
of totality and correctness for a given graph also costs (2)
in units. Every true joint letter test on an arbitrary binary
word grammar and arbitrary addition-grammar addresses, of
combined size $m$ including the explicit requests, consequently
has a proof of $O(m^{39/20}\log(m+2))$ written characters.
There is no place-system, bit-sparsity, or rank restriction on
the given lengths. A fixed number of tests of an arbitrary
signed sum of addition outputs for equality fits the same bound.

The verifier may have many accepted witnesses for one output.
We prove totality using small **circuits combining witnesses**
and universal Boolean implications covering all their inputs.
Existence of witnesses in the external construction alone would
not prove totality in PA. The result does not give a deterministic
circuit for (1) at the stated size or price all modules of the
unrestricted proof conversion.

## 1. Sparse linear systems

First arrange both indegree and outdegree at most two. A vertex
with many incoming edges can receive them via a binary tree
of new vertices all pointing toward that vertex. Each incoming
edge has its own route, unique onward to its original target.
This uses a linear total number of new vertices. Input masks
vanish on new vertices. Contraction and expansion of the routes
give a bijection on paths with original endpoints. This is a
finite graph identity provable in PA by the two path operations,
or by the copy recurrence on the new unary vertices. The
static lists, incoming edges and links can be checked in
linear units by their projections and inverse lists as in
[the carry certificate](EQUALITY-ONLY-CARRIES.md#3-checking-all-cuts-at-the-claimed-price).

Let $n=O(m)$ now count vertices, $M=I-A^\top$, and use both
$M$ and $M^\top$ in the construction below. Each is triangular
with diagonal one, with sums of absolute values at most three
in each row and column. Their inverses are integral. Our first
task is to represent the unique solution
\[
                        My=x,\qquad x\in\{0,1\}^n               \tag{3}
\]
and to merge such representations. Reversing the vertex
order when needed gives the other orientation. Put
\[
            r=\max(4,\lceil n^{1/3}\rceil),\qquad H=r^2 .
\]
The solution may have $n$ coordinates of order $n$ bits each.
We use $n$ coordinates of $O(H)$ bits and $O(r)$ additional
coefficients of $O(H)$ bits. All the following matrix choices
up to §4 are external, finite nonuniform constructions.

## 2. A small family of integer correction vectors

Write $R_0=M^{-1}$. Repeat maximal-entry elimination, stopping
when the largest absolute residual entry is at most $2^H$.
At step $j$ choose a largest absolute entry $p_j=R_{j-1}[a_j,b_j]$
and put
\[
       u_j=R_{j-1}[:,b_j]/p_j,\qquad
       R_j=R_{j-1}-u_j R_{j-1}[a_j,:] .
\]
The selected rows and columns become zero permanently.
There are $s\le 2r$ steps, and for
$t_j=\lceil\log_2|p_j|\rceil$,
\[
                         \sum_{j=1}^s t_j\le3n.                \tag{4}
\]
Indeed the product of the absolute pivots equals the absolute
minor of $M^{-1}$ at the chosen rows and columns. Adjoin to
$M$ the coordinate columns for the selected columns and below
it the coordinate rows for the selected rows, with zero lower
right block. Block elimination gives the minor in absolute
value because $\det M=1$. The enlarged determinant is bounded
by $4^n$ by expanding over permutations and using the row sums.
Now $|p_j|>2^H$ and $n\le r^3$. This gives the bounds as in
[integer elimination](DYNAMIC-ADDITIVE-COUNTS.md#2-a-bound-on-the-sizes-of-the-pivots).

Three further facts are needed.

* $\|u_j\|_\infty=1$, $u_j[a_j]=1$ and $u_j[a_i]=0$ for $i<j$.
* $\|M u_j\|_\infty\le 2^{j-1}/|p_j|$. Indeed multiply the
  definition of the pivot column by $M$. In the numerator
  the original column gives one unit vector. Earlier steps
  subtract $(Mu_i)R_{i-1}[a_i,b_j]$, with
  $|R_{i-1}[a_i,b_j]|\le |p_i|$. Induction gives
  $1+\sum_{i<j}2^{i-1}=2^{j-1}$.
* If $y=M^{-1}z$ is zero on the first $j$ pivot rows, then
  $y=R_j z$. Each successive rank-one update has multiplier
  zero on this vector, by induction.

For each $j$ take exponents $e=0,H,2H,\ldots$ through
$t_j$, including the final $t_j$ exactly once even if it
is not a multiple of $H$. Use the integer columns
\[
         V_{j,e}=\lfloor 2^e u_j\rfloor,\qquad
                         B_{j,e}=M V_{j,e} .                  \tag{5}
\]
Here the floor is componentwise. Write $V,B$ for the matrices
of these columns, in the same order. Their number $d$ satisfies
$d\le 2s+\sum t_j/H\le7r$. Entries of $V$ have $O(n)$ bits.
The much smaller coefficients of $B$ satisfy
\[
                  \|B_{j,e}\|_\infty \le 2^{2r+3}.             \tag{6}
\]
Indeed $2^{t_j}\le2|p_j|$ and rounding costs at most three
after applying $M$. In particular $B$ has width $O(r)$ per
entry, including the sign. On the pivot rows in the first
bullet the floors preserve the exact zeros and powers of two.

### Representing a solution

There exist signed integer vectors $w,c$ with
\[
        y=w+V c,\qquad x=Mw+B c,\qquad
              \|w\|_\infty,\|c\|_\infty<2^{32H}.               \tag{7}
\]
More precisely one can find $c$ given just the entries of
$y$ in the $s$ selected rows. Set $W_j=H+10rj$.
Process these rows in pivot order. At step $j$ subtract
from $y[a_j]$ the contributions already assigned in previous
steps. Decompose the remaining signed integer $z_j$ as
\[
                       z_j=\sum_e 2^e c_{j,e}.                \tag{8}
\]
Use consecutive chunks of the magnitude between the chosen
exponents, assigning all higher bits to the coefficient at
$t_j$, and apply the common sign. Subtracting the corresponding
columns of $Vc$ clears this pivot row without affecting the
earlier ones.

To check widths, after $j-1$ steps all assigned coefficients
have magnitude below $2^{W_{j-1}}$ by induction. If $y'$ is
the remaining vector, then by (6)
\[
              \|M y'\|_\infty
                \le 1+7r\, 2^{2r+3+W_{j-1}}
                \le 2^{W_{j-1}+6r}.
\]
The third bullet gives $y'=R_{j-1} M y'$. Thus
\[
                    |z_j|\le n\,2^{t_j+W_{j-1}+6r}
                                \le 2^{t_j+W_{j-1}+9r}.
\]
The high coefficient in (8) is below $2^{W_j}$, as are the
lower chunks of at most $H$ bits. Finally $W_s\le21H$, and
the last residual has
\[
                  \|w\|_\infty
                        \le n\,2^{H+W_s+6r}<2^{32H}
\]
by the stopping rule. This also works with zero pivots.
After (8) the vector $w$ can be computed by solving the
triangular system $Mw=x-Bc$ with these short words.

## 3. Cost of multiplying the small-coefficient matrix

We will need both $B c$ and $B^\top w$ for arbitrary input
words of $O(H)$ bits. All factors have their dimensions
specified in (5)–(7). The Boolean cost of either operation
is $O(r^{3+\log_2 7+1/32})$, which fits (2).

To see this, split each input magnitude into $O(r)$ limbs
of $r$ bits and apply its sign to each limb. The input
vectors now give matrices with $O(r)$ columns. For $B c$,
multiply the $n$ by $O(r)$ static matrix by an $O(r)$ by
$O(r)$ input matrix. For $B^\top w$ the dimensions are
$O(r)$ by $n$ and $n$ by $O(r)$. Block the long dimension
into $O(1+n/r)=O(r^2)$ blocks. Pad the other dimensions
to a common power of two of order $r$. Thus a block needs
one square matrix multiplication on $O(r)$-bit entries.

For precision, for factors with quadrant arrays
$(a,b;c,d)$ and $(e,f;g,h)$ use the seven products
\[
 \begin{array}{ll}
 U=(a+d)(e+h),&V_0=(c+d)e,\\
 W=a(f-h),&X=d(g-e),\\
 Y=(a+b)h,&Z=(c-a)(e+f),\\
 T=(b-d)(g+h).
 \end{array}
\]
The output quadrants in row order are
$U+X-Y+T,\ W+Y,\ V_0+X,\ U-V_0+W+Z$ by expansion.
Recursing gives $O(r^{\log_2 7})$ scalar operations,
including all additions. Each descent adds a constant
number of bits to the factor widths. Recombination on the
way back adds another $O(\log r)$ bits to product widths,
so $O(r)$ bits suffice throughout. For a scalar product of
$v$-bit factors use $O_\alpha((v+1)^{1+\alpha})$ gates for
fixed $\alpha=1/32$, by the
[fixed block multiplication argument](SMALL-RESIDUES-AND-SAMPLED-RANKS.md#reconstructing-a-digit-sum).
Signs use the ordinary magnitude product and sign gate.
Combining the blocks of the transposed product by addition
costs $O(r^2 r^2 r)=O(r^5)$ gates, still with $O(r)$-bit
entries. For either product combine the shifted limb results
in linear cost in their total bits. For example, put positive
and negative magnitudes in separate channels, and partition
the limb positions modulo a fixed constant large enough that
the shifted $O(r)$-bit words in a channel are disjoint.
Only constantly many final wide additions or subtractions
per output coordinate are then necessary.

The cost follows because $r^2 r^{\log_2 7}r^{1+1/32}$
has exponent $3+\log_2 7+1/32<3(39/20)$ in $r$.
The $O(nr^2)$ static bits of $B$ also fit this estimate.

## 4. A verifier and a circuit for combining witnesses

The verifier $T_M(x,w,c)$ just tests the short-word ranges
and the equation $Mw+B c=x$. It uses §3 and $O(nH)$
additional gates. Externally every accepted witness represents
the unique vector $M^{-1}x=w+Vc$. We do **not** expose $Vc$
as an $n$-vector of long words in the circuit.

We need a deterministic circuit that produces a fresh verified
witness from either of the following two sources.

1. Two accepted witnesses at disjoint bit masks $x_1,x_2$,
   with target mask $x=x_1+x_2$.
2. A vertex $i$ and accepted witnesses at the singleton
   masks of its two children, with missing children replaced
   by zero masks, and target $x=e_i$. Here a child of $i$
   refers to $M e_i=e_i-\sum_{i\to j}e_j$. This uses the
   graph with reversed edges for the other system. The two
   children may coincide.

In both cases the new exact solution is the sum of the two
represented vectors, with $e_i$ added in the second case by
the displayed column identity. Its selected $s$ coordinates
can be computed explicitly as sums of the two $w$ entries,
the indicated direct bit if needed, and the corresponding
rows of $V$ applied to the input coefficients. Only the
$s$ by $d$ table $V[\{a_j\},:]$ is used here. The very same
table suffices to implement (8) sequentially, since only
the previously assigned contributions on the queried pivot
row have to be subtracted. There are $O(r^2)$ products of
$O(n)$-bit words, costing $O(r^2(n+1)^{1+1/32})$ gates.
The table itself has $O(r^2(n+1))$ bits. Both costs fit (2).
Comparison, sign and chunk extraction can use a linear number
of gates in the available widths per product or digit.

Recompute $w$ using $Mw=x-Bc$ and a triangular pass. The
right side has width $O(H)$ by (6), and the solution has
width $O(H)$ by §2. Each row involves at most two previously
known entries. This costs §3 plus $O(nH)$ gates. For inputs
outside the promises the circuit must still be a total
Boolean list. Use full widths with fixed sign headroom,
truncate out-of-range values when passing them on, and
optionally set failure flags. These choices are immaterial
on promised inputs. The result on those inputs is an
accepted pair by (7). No bound on an arbitrary input witness
beyond the verifier's own short-word ranges is required.

### Reading a scalar with two dynamic masks

Perform the same construction for $M^\top$. Put tildes on
its matrices and witnesses, so $\mu=M^\top\widetilde w+
\widetilde B\widetilde c$. Given witnesses for $\lambda$ and
$\mu$, the answer to (1) is
\[
 \begin{split}
  F(\lambda,\mu)
   &= (w+V c)^\top\mu\\
   &= w^\top\mu+
         c^\top \big(B^\top\widetilde w+
                         (V^\top\widetilde B)\widetilde c\big).
 \end{split}                                                     \tag{9}
\]
Here $V^\top M^\top=B^\top$. The static table
$V^\top\widetilde B$ has $O(r^2)$ entries of $O(n)$ bits by
(5)–(6). Its matrix-vector product and the final dot product
use $O(r^2)$ ordinary wide products as above. Apply §3 to
$B^\top\widetilde w$. For $w^\top\mu$ use a balanced tree
of signed additions, costing $O(nH)$ gates, since there are
$n$ terms of $O(H)$ bits. Signed intermediates in (9) have
$O(n)$ bits by the bounds on all input words and matrices.
The result on valid witnesses is nonnegative and less than
$2^{n+1}$ by the binary path recurrence. All static data used
by the circuit have been counted. In particular it stores
neither the whole of $V$ nor the inverse matrix of the graph.

## 5. Arithmetic totality and correctness

This is the reason for including the circuit of §4. Use
actual finite gate lists for the verifier, the combining
circuit and the scalar extraction, with fixed PA graphs for
their evaluations. Gate indices, projections, lengths and
predecessor relations use the
[finite slot calculation](NEAR-QUADRATIC-CONVERSION.md#2-charging-finite-slots-and-universally-indexed-tests).
The lists, as Boolean functions on bit strings, have unique
runs at every input by fixed PA induction on the list. We
do not claim a similar uniqueness for the auxiliary strings
$w,c$.

Prove the following implications for each orientation by
the universal bit-law test. The zero masks with zero
witnesses pass. For an arbitrary vertex and witnesses
passing at its two child singleton masks, the combining
list gives a passing witness at the vertex singleton.
For disjoint masks and witnesses passing there, the other
use of the list gives a passing witness at the union.
Each implication is a true propositional consequence of
the **actual bit laws** by §4, for arbitrary input bit
assignments meeting the guards. Use one-hot node inputs,
the two static child maps, and explicit guards on absent
children as in [the path certificate](JOINT-LETTERS-BY-PATH-CIRCUITS.md#one-hot-inputs-and-static-edges).
Even a direct scan of $O(n)$ small graph rows on each of
the boundedly many queries would cost only $O(n\log(n+2))$
units. The target bit vectors, child masks, disjointness
test and identification of the actual output and verifier
ports are included in the implications.

PA applies the implications to the runs and generalizes.
Induction on the vertices gives a passing witness for every
singleton, using zero witnesses in absent slots. Induction
adjoining set bits one by one gives a passing witness for
every mask. These are two fixed inductions on finite coded
objects. No step of the written proof instantiates the
whole combining circuit separately at every vertex or mask.

Now compare the scalar extractor on any two sets of passing
witnesses for the same masks. Require equality, and require
the output to be in the stated unsigned range. Also require
zero at the zero first mask and the identities
\[
  F(e_i,\mu)=\mu_i+\sum_{i\to j} F(e_j,\mu),\qquad
  F(x_1+x_2,\mu)=F(x_1,\mu)+F(x_2,\mu)
\]
for disjoint $x_1,x_2$ in the second identity. Take one
arbitrary vertex in the first identity and compare after
zero extension, keeping all carries. Require these laws
only on passing witnesses for every involved call. They
are true on every assignment to the actual circuit inputs
under the guards by (9). Thus they too are supplied by
the universal tautology test at a bounded number of copies.
By the established existence and uniqueness of the answer,
PA can now reason about an ordinary total numerical graph.
One induction on the vertices and one on the mask prefix
identify it with the finite path count in (1).

All the arithmetic statements here are about gate runs,
bit strings and the elementary path recurrence. The external
Gaussian eliminations, integer roundings and fast matrix
products are needed to justify the propositional implications.
PA need not prove those algorithms correct or obtain a table
of arithmetic identities for their large coefficients. With
the concrete finite projection and gate templates these
arguments cost (2) in units.

## 6. Applications and limits

For a word grammar give a terminal unit weight and a join
zero weight to count lengths, or put ones only at letters
of a queried name. Add a separate unary copy of the left
child for each possible right turn. This is still a linear
size graph before and after the degree adjustment. A mask
selecting these copies gives the position on a structural
path. Put the addition-grammar addresses on another part
of the graph, with constant terminals marked as zero or
one. A singleton at a designated output returns its value.
These are all instances of (1). A signed sum uses its two
nonnegative parts.

Apply the [joint letter argument](JOINT-LETTERS-BY-PATH-CIRCUITS.md#3-a-linear-cost-way-to-use-exact-circuits)
to one arbitrary request and a structural path, with these
verified numerical outputs. For every genuine request a
path exists. PA has witnesses for the path's position and
the requested address by §5. In the external Boolean
implication any passing witnesses give the true values,
so equality of those positions forces the claimed letter.
A bounded number of invocations and the static input and
request projections fit (2), proving the announced bound.
In particular this applies to arbitrary signed addition
identities on queried masks without the structural bounds
of the [place-system method](EQUALITY-ONLY-CARRIES.md).
The [typed single-spine reduction](INDEXED-PARITY-CERTIFICATES.md)
carries the same power saving to its recognition predicate
with the supplied syntax and side certificates.

The method supplies a scalar or a fixed number of scalar
outputs. It does not provide a whole array of $n$ simultaneous
wide prefix sums at this cost. Other modules of the unrestricted
conversion, including the many static interval ranks and
scope tests, have separate charges. Neither linear noticing
nor a fixed power saving for the full aligned $F$ follows
from this note.

## 7. Finite replay

Run `python -B verify_subquadratic_paths.py`. Independent
AI review checked the pivot bounds, signed extraction,
gate exponents and witness totality. The integer replay
tested 170 degree adjustments, 1,982 singleton combinations,
233 mask pairs including outputs through 177 bits, 252
noncanonical witnesses and 6,561 small seven-product identities.
It also encountered signed correction matrices and multiple
pivots. It does not generate PA files or measure asymptotic
circuit complexity.

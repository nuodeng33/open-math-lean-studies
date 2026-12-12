# O1 — short integer witnesses from singular vectors

Use the [path-count problem](SUBQUADRATIC-PATH-COUNTS.md)
and its [finite-slot PA assumptions](NEAR-QUADRATIC-CONVERSION.md#2-charging-finite-slots-and-universally-indexed-tests).
All matrix choices in this note are external. The circuits
use finite integers, including explicitly priced dyadic
approximations. No real-valued gate is needed.

**Theorem.** Let $A$ count child edges of a fixed acyclic
grammar on $m$ vertices with at most two children per vertex.
Repeated edges and paths of length zero are allowed. For two
arbitrary input bit vectors $\lambda,\mu$ the integer
\[
                \lambda^\top(I-A)^{-1}\mu
\]
has a total Boolean verifier with a unique accepted answer in
\[
                            O(m^{17/10})                         \tag{1}
\]
bounded-fan-in gates. Under the same hypotheses as in the
earlier proof the PA cost of totality and identification is
also (1) in units. Auxiliary witnesses may be nonunique.

Consequently the path guards, sampled dynamic interval
verification and first-difference verification cost
$O(m^{37/20}\log^2(m+2))$ units. With the
[signed suffix algorithm](SIGNED-SUFFIX-BOUND.md)
the resulting aligned bound in written characters is
\[
            O\big((k+2)^{19/10}\log^{41/10}(k+4)\big).          \tag{2}
\]
The proof-length conclusion retains the stated implementation
assumptions. The new path verifier does not give a deterministic
circuit computing all simultaneous answers.

The main changes to the earlier verifier are a constant bound
on the entries of the two correction matrices, a way to
combine *arbitrary* passing witnesses using only short
approximations to a selected square inverse, and a structured
calculation of the pairing between the two corrections.

## 1. A short representation of a solution

Use the [degree reduction and orientation](SUBQUADRATIC-PATH-COUNTS.md#1-sparse-linear-systems)
of the earlier argument. After adding vertices on which input
bits are zero for the original query, write $n=O(m)$ and
$M=I-A^\top$ for the adjusted graph. The auxiliary masks on
this graph are unrestricted during the singleton and union
inductions, including at the added vertices. Both maximum absolute row and column sums of
$M$ are at most three, and $M$ is unit triangular. We may pad
to $n\ge64$. Put $H=\lceil\sqrt n\rceil$, $R=M^{-1}$.
Use a real singular value decomposition
\[
              R=\sum_j \sigma_j u_j v_j^\top .
\]
All $\sigma_j\ge 1/3$, since $\|M\|_2\le3$, and
$\prod_j\sigma_j=1$. Keep only $\sigma_j>2^H$, say $s$ of
them. Write $U$ for the matrix of these $u_j$ and put
$t_j=\lceil\log_2\sigma_j\rceil$ for the retained indices.
Then $s=O(n/H)$ and $\sum_jt_j\le3n$, by bounding the
product of singular values greater than one by $3^n$.

For each retained $j$ take the exponents
$e=0,H,2H,\ldots$ through $t_j$, including $t_j$ exactly
once even when it is not a multiple of $H$. Let $d$ be the
number of pairs $(j,e)$, so $d\le2s+3n/H=O(H)$. Use columns
\[
       S_{j,e}=2^e u_j,\qquad V_{j,e}=\lfloor S_{j,e}\rfloor,
       \qquad E=V-S,\qquad B=MV .                            \tag{3}
\]
All floors are componentwise. For the transposed problem
use the **same decomposition** with $u_j,v_j$ exchanged and
write tildes for its matrices. Since $Mu_j=v_j/\sigma_j$,
\[
      |(MS)_{i,(j,e)}|\le 2,\qquad
      |E_{i,(j,e)}|\le1,\qquad |B_{i,(j,e)}|\le5.             \tag{4}
\]
The same holds in the other orientation.

At mask $x$ accept signed integer vectors $w,c$ of dimensions
$n,d$, with every magnitude below $2^{16H}$, exactly when
\[
                         Mw+Bc=x .                           \tag{5}
\]
In particular $y=Rx=w+Vc$ on every accepted input. A check
of (5) only needs the small coefficients in (4). We will
also need a circuit which, given any representation
\[
            y=Rx=w_*+Vc_*,\qquad
            |w_*|_\infty,|c_*|_\infty <2^{16H+2},           \tag{6}
\]
for a bit mask $x$, returns a passing witness in (5).

### Selecting coordinates

Choose a set $I$ of $s$ rows maximizing $|\det U_I|$.
This maximum is nonzero by orthonormality. Put $T=U_I^{-1}$.
Every entry of $UT$ has absolute value at most one, by
replacing a row of $U_I$ and expanding the determinant.
Each column of $T$ has the same Euclidean norm as the
corresponding column of $UT$, so all entries of $T$ have
absolute value at most $\sqrt n$. With $s=0$ take all the
correction arrays empty.

Write $y=U\alpha+\rho$, where
$\alpha_j=\sigma_j v_j^\top x$ and
$\|\rho\|_2\le2^H\sqrt n$ by the discarded singular values.
For any coefficient vector $c$ put
$C_j(c)=\sum_e 2^e c_{j,e}$. The following identity avoids
storing the long entries of $V_I$:
\[
               T y_I=C(c_*)+T\big((w_*)_I+E_I c_*\big).
                                                                    \tag{7}
\]
Indeed $Sc_*=U C(c_*)$. The first term on the right is an
integer vector. In the second term replace $T,E_I$ by
entrywise dyadics with errors at most $2^{-64H}$ and use
exact arithmetic on the replacements. Each entry changes
by less than $1/4$. For example, with $\eta=2^{-64H}$,
an upper bound on the error is
\[
          s\eta\big(1+d+(\sqrt n+1)d\big)2^{16H+2}.
\]
This follows by changing $T$ first, then $E_I$ with the
new $T$. The bound is below $1/4$ for $n\ge64$.

Round the resulting right side of (7) to nearest integers
$\beta_j$, using a fixed tie rule. Then
\[
      |\beta_j-\alpha_j|\le 1+s n 2^H,\qquad
      |\beta_j|\le 2^{t_j}\sqrt n+1+s n 2^H.                \tag{8}
\]
Split each magnitude $|\beta_j|$ at the chosen exponents
and give the chunks its sign, assigning everything from
$t_j$ upwards to its last chunk. These signed digits form
$c$ with $C(c)=\beta$. Their magnitudes are at most
$2^H+3n^2$, since the ordinary gaps are at most $H$ and
$\sigma_j>2^H$. Now
\[
       y-Vc=\rho+U(\alpha-\beta)-Ec
\]
has absolute entries bounded by
$2^H\sqrt n+s(1+s n2^H)+d(2^H+3n^2)<2^{16H}$.
Thus a triangular solve $Mw=x-Bc$ computes the desired
short $w$. This proves the promised normalization. No
long vector $y$ is materialized.

For the two combining operations of
[the previous verifier](SUBQUADRATIC-PATH-COUNTS.md#4-a-verifier-and-a-circuit-for-combining-witnesses)
use (6) with sums of the given $w$'s and $c$'s. In the
singleton step also add the required unit vector to $w_*$,
since $Me_i=e_i-\sum_{i\to j}e_j$. Missing children use
the zero witness. In the union step the two masks must
be disjoint. These operations meet the magnitude bounds
in (6) even for noncanonical passing inputs.

## 2. Extracting the scalar without a dense array of long words

For witnesses in the two orientations at $\lambda,\mu$ use
the exact identity
\[
     (R\lambda)^\top\mu
      = w^\top\mu+c^\top B^\top\widetilde w
                   + c^\top Q\widetilde c,
             \qquad Q=V^\top\widetilde B.                   \tag{9}
\]
The last matrix would be expensive if stored as unrestricted
wide entries. Instead,
\[
       Q=S^\top M^\top\widetilde S
                       +(MS)^\top\widetilde E+E^\top\widetilde B.
\]
The last two terms together have entries of magnitude at
most $7n$ by (4). The first has entries
\[
       {\bf1}_{j=k}\,2^{e+f}/\sigma_j
       \quad\text{at }((j,e),(k,f))
\]
by orthogonality of the $v_j$. Use the static integers
$P_j=\lfloor 2^{2t_j}/\sigma_j\rfloor$. The matrix
\[
      Q^0_{(j,e),(k,f)}
           ={\bf1}_{j=k} P_j 2^{e+f-2t_j}
\]
therefore differs from $Q$ by at most $7n+1$ in each
entry. Store the entries of $Q-Q^0$ rounded to $64H$
fractional bits, calling the resulting dyadic matrix $Z$.
It has $O(H)$ bits per entry, including sign and integer part.
Compute exactly
\[
       c^\top Z\widetilde c+
         \sum_j 2^{-2t_j} P_j C_j(c) C_j(\widetilde c).       \tag{10}
\]
The error from the last term of (9) is at most
$d^2 2^{32H-64H}<1/4$ for passing inputs. Rounding (10)
once, **after** summation, gives the exact integer because
$Q$ is integral. The $P_j$ and $Z$ are the only stored
data for this part. In particular it would be incorrect
to round each summand of (10) separately.

## 3. Gate accounting

### Products with $B$ and $B^\top$

The only external fast-matrix input used for (1) is that
the square matrix multiplication exponent over the rationals
is strictly below $12/5$. The classical bound of
[Coppersmith and Winograd, *Matrix multiplication via arithmetic progressions*](https://www.sciencedirect.com/science/article/pii/S0747717108800132)
suffices. See also [Yuster and Zwick, §2.2, Theorem 2.1](https://people.csail.mit.edu/virgi/6.890/papers/sparsemult.pdf#page=5)
for the arithmetic-operation formulation.

For clarity, this implies a Boolean cost $O(H^{12/5})$ for
multiplying two square matrices of order $O(H)$ with bounded
integer entries. Here is the conversion to finite widths.
Fix one sufficiently large block size $b$ with a rational
bilinear algorithm of rank $r<b^{12/5}$. One obtains this
form from the arithmetic bound by retaining the parts of
bidegrees $(0,0),(1,0),(0,1),(1,1)$ in the two input
matrices. Each multiplication adds at most two products of
linear forms to the span of the bilinear parts, so the
constant factor fits the strict exponent gap for large $b$.
Use the ring-operation version with rational constants.
If necessary pad the product list to have $r>b^2$.

Clear the fixed denominators of both families of linear
forms and the output recombination. This gives integral
formulas for $D$ times the product for a fixed positive
integer $D$. Recurse on blocks to depth $j$, padding to
the next power of $b$. The final factor is $D^j$ by
linearity of the recombination at each level. Each descent
multiplies the maximum input magnitude by a fixed constant
at most. Leaf multiplication and $j$ levels of integral
recombination still give $O(1+j)$ bits per number. There
are $O(r^j)$ scalar operations. A schoolbook exact division
by $D^j$ on each final entry and polylogarithmic bit costs
for the other operations fit $O(H^{12/5})$ by the strict
rank inequality.

For $Bc$, give the binary digits of each signed magnitude
its sign. This makes a $d$ by $O(H)$ matrix of entries
$0,1,-1$. Multiply by the $n$ by $d$ matrix $B$ of (4).
Split the long dimension into $O(n/H)$ blocks of size at
most $H$. For $B^\top\widetilde w$ split the shared
dimension $n$ the same way, and sum the block products.
Both costs are
\[
                       O((n/H)H^{12/5})=O(n^{17/10}).
\]
Adding the block products costs $O(nH\log(n+2))$ gates
since each partial digit sum has $O(\log(n+2))$ bits.
To recombine shifted digit sums split by sign, then by
digit position modulo a width $O(\log(n+2))$ bounding these
magnitudes in bits. The shifted pieces in one class are
disjoint. A logarithmic number of wide additions per row
therefore suffices, with $O(H+\log(n+2))$ bits each.
This is within the same price. Store the $O(nd)$ constant
entries explicitly.

### Other arithmetic and data

Use the [fixed block integer multiplication construction](SMALL-RESIDUES-AND-SAMPLED-RANKS.md#reconstructing-a-digit-sum)
at exponent $1+1/32$. All of the following fit (1).

* The tests in (5) and the triangular recovery of $w$
  need $O(nH)$ gates beyond the multiplications by $B$.
  Each row involves at most two earlier entries. Use
  constant extra headroom plus $O(\log(n+2))$ bits and
  allow truncation on failed promises.
* The dyadic calculation in (7) and the short part of
  (10) need $O(H^2)$ products on $O(H)$-bit words,
  including sign, fractional and summation bits. This
  costs $O(H^{3+1/32})$. Their stored tables $T,E_I,Z$
  use only the stated rounded entries, costing $O(H^3)$
  bits. The short dot products in (9) also fit.
* Every $t_j$ is $O(n)$ and there are $O(H)$ digits
  altogether. Exact shifts and sums for $C$, the last
  addition in (7), and chunk extraction cost $O(nH)$
  gates even at full width per digit. The long part of
  (10) needs $O(H)$ products on $O(n)$ bits and a common
  dyadic denominator of $O(n)$ bits. Its cost is
  $O(H n^{1+1/32})$, including the final rounding.
  The integers $P_j$ and the index data fit this bound.
  At no point is the array of $n$ by $d$ *wide* entries
  of $V$ stored.

Every list is a deterministic total bit circuit on arbitrary
inputs, using defaults or truncation outside the specified
promises. In particular the normalization uses an ordinary
integer approximation to a correction, not a test of which side
of a real rounding boundary an input lies on. The error bounds
apply for all allowed input witnesses.

If the seven products alone from
[the earlier verifier](SUBQUADRATIC-PATH-COUNTS.md#3-cost-of-multiplying-the-small-coefficient-matrix)
are used, the block products cost
$O(n^{(1+\log_2 7)/2}\operatorname{polylog}n)=O(n^{191/100})$.
The other estimates are unchanged. Thus even this version
improves the earlier $39/20$ path exponent, but the stronger
consequences below use (1).

## 4. PA verification

Keep the [universal implications and inductions](SUBQUADRATIC-PATH-COUNTS.md#5-arithmetic-totality-and-correctness)
of the previous verifier. We give the dependencies to
specify exactly what carries over.

* The zero mask and zero witness pass in both orientations.
  The combining circuits from §1 take passing witnesses
  to a passing witness at a vertex from its children, and
  at a disjoint union from its parts. In the second
  orientation the graph is reversed. Use one arbitrary
  vertex or two arbitrary masks, with the actual gate laws,
  equality of the appropriate ports, the disjointness or
  child-map conditions and the acceptance tests. The two
  implications follow externally for every assignment from
  (5)–(8). Thus the actual propositional implications are
  Enderton tautologies. PA applies them to the total gate
  runs. Induction on vertices and then on a growing mask
  proves existence of a passing witness for every mask.
* Under acceptance in both orientations the scalar is
  uniquely determined by (9)–(10), nonnegative and below
  $2^{n+1}$ by the two-child recurrence. For the first
  mask it vanishes at zero, is additive over disjoint
  unions and obeys the singleton recurrence with direct
  term $\mu_i$ and one contribution per child edge.
  Compare two arbitrary passing sets of witnesses for
  uniqueness. Test each identity on arbitrary masks or
  one arbitrary vertex, retaining the full output carries.
  These are again actual propositional consequences of the
  concrete laws and acceptance guards. PA uses existence
  and uniqueness, then the same two inductions to identify
  the answer with the arithmetic path count.

Only a bounded number of copies of the lists is needed.
The [slot and projection charges](NEAR-QUADRATIC-CONVERSION.md#2-charging-finite-slots-and-universally-indexed-tests)
are linear in the explicitly counted data and gates in
units. The arithmetic proof does not verify a singular
value decomposition or a bound on matrix multiplication
exponents. Those external facts are used to choose the
finite lists and prove the Boolean implications tautological.
This establishes (1) and its PA assertion.

## 5. Repricing the original one-row tests

Set $L=\lceil\log_2(m+2)\rceil$ and round
$b=m^{17/20}$ upward to a power of two. For the
[local path, bracket and mark guards](POLYNOMIAL-PATH-GUARDS.md)
use groups of $b$ indices. The number of groups is
$O(1+m/b)$. The exact signed sums, the local
sign-preserving scans and the wide connections have costs
\[
     O((1+m/b)m^{17/10}),\qquad
     O(mbL),\qquad O((1+m/b)m)
\]
respectively. All fit $O(m^{37/20}L)$ units. One queried
prefix and its predecessor, or one queried selected field,
still use a bounded number of exact sums. The signed split,
the local selectors and the use of eligible indices in
the PA guards are unchanged.

For [sampled interval verification](SAMPLED-BOUNDARY-PATHS.md)
take the near-predecessor window of size $b$. The near
comparisons cost $O(mb+m^{3/2}L)$ and the far slots and
sentinel use $O((1+m/b)m^{17/10})$ for their numerical
calls. The scans for flags and copying paths cost
$O(m(1+m/b)L)$, and the additional checks on one output
path use the repriced guards. The previous totality
argument gives $O(m^{37/20}L^2)$ units.

For [first differences of names](FIRST-DIFFERENCE-BANDS.md)
adjust also the advice parameters. Use band width
$w=\lceil m^{1/6}\rceil$, heavy threshold
$\lceil m^{1/3}\rceil$ and sampling threshold
$R_*=\lceil m^{2/3}\rceil$.

* There are $O(m^{5/6})$ bands and $O(m^{2/3})$ heavy
  bands. The light groups number at most
  $O(w\sum_{\rm light} n_j^2)=O(m^{3/2})$, using the
  same bound per band with $n_j$ rules. Sampling at rate
  $\min(1,3\log(m+2)/R_*)$ gives $O(m^{5/6}L)$ selected
  groups covering each comparison's first $R_*$ light
  opportunities when present. Their wide constants cost
  $O(m^{11/6}L)$ bits. Before stopping at most
  $O(m^{2/3})$ digits per pair are paid, each of width
  $w$, and the short advice costs $O(L)$ per band.
  Thus the advice scan costs $O(m^{11/6}L)$. Even
  rescanning one selected digit list per band costs
  only $O(m^{5/3}L)$.
* Group $\lceil b/w\rceil$ bands into a batch. Its
  grid width is $O(b+L)$ and the number of exact
  restarts is $O(1+m/b)$. Each vertex is scanned once
  per path, with the same rounding safety margin as
  before. The scan and per-band probe construction cost
  $O(mbL)$, and all exact starts cost
  $O((1+m/b)m^{17/10})$. The final single lookup and
  exact origin are included. The ordered use of the
  total verifiers, followed by the all-input digit
  tests, is unchanged.

This gives $O(m^{37/20}L^2)$ units for the entire
first-difference verification as well. In the
[one-row assembly](SIGNED-SUFFIX-BOUND.md#3-from-the-jobs-to-a-proof-length-estimate)
the bounded number of these costs replaces the previous
$O(m^{79/40}L^2)$ term. All joint literal outputs remain
as in that proof. Thus the written charge, including
the identifier factor, is
\[
                O(m^{37/20}L^3+m^{19/10}L^6).
\]
Substituting $m=\Theta((k+2)/\log(k+4))$ gives (2).
This is a classical conditional proof-length argument.
It does not give a matching lower bound, a compiled
Enderton proof file or a formal verification of the PA
implementation.

## 6. Verification scope

Run `python -B verify_spectral_paths.py` with mpmath installed.
The replay uses degree-two graphs of order 64 with double edges
in chains of different lengths, including the empty-correction
case. Their disjoint supports give a diagonal coordinate inverse.
It uses high precision to select the advice, then integers for
the combining and extraction circuits and an independent exact
triangular solve for comparison. The run checked 240 combined
witnesses, including 180 noncanonical inputs, and 120 recovered
scalars. It does not certify the numerical singular vectors,
test every dense coordinate inverse or implement fast matrix
multiplication in the checker.

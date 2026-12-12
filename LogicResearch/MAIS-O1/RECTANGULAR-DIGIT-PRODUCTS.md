# O1 — rectangular digit products and the joint eleven-sixths upper bound

Use the [spectral path verifier](SPECTRAL-PATH-COUNTS.md)
and the [sparse-fork literal evaluator](SPARSE-FORK-BLOCKS.md).
The square blocking of the two digit-matrix products can be
removed. For $m$ vertices the result is a total path-count
verifier of size $O(m^{33/20})$. Under the stated finite-slot
and all-tautologies hypotheses this is also its PA charge in
units. Consequently the original one-row tests cost
$O(m^{11/6}\log^2(m+2))$ units.

In particular, under the aligned implementation assumptions
of [the signed-suffix assembly](SIGNED-SUFFIX-BOUND.md#3-from-the-jobs-to-a-proof-length-estimate)
one obtains
\[
 \boxed{\displaystyle F(k,n)=
     O\big((k+2)^{11/6}\log^{25/6}(k+4)\big)}                 \tag{1}
\]
uniformly in $n$. Here $F$ uses the **charged length of a written
proof**, not a circuit-size surrogate. This is conditional on
the same PA realization, and is not a matching joint asymptotic.

## 1. The external matrix input and bit costs

Use the classical rectangular multiplication bound
$\omega(1,1,2)\le 3.256689<33/10$ from
[François Le Gall, *Faster Algorithms for Rectangular Matrix
Multiplication*, Table 1](https://arxiv.org/pdf/1204.1111#page=4).
The only property needed is a strict gap below $33/10$ for
the exponent over the rationals. The three dimensions can
be permuted. Indeed the trilinear form
$\sum_{i,j,k}X_{ij}Y_{jk}Z_{ki}$ is invariant up to variable
renaming and transposition. A decomposition into products of
three linear forms gives the bilinear output algorithm by
reading the coefficients of the third family of variables.
This also explains the two conventions for the exponent's
arguments.

For clarity, the external bound gives ordinary bounded-fan-in
Boolean circuits of size $O(h^{33/10})$ for the product of
bounded integer matrices with the three dimensions $h^2,h,h$
in any order. Fix a sufficiently large integer $b$ with a
rational bilinear algorithm of rank $r<b^{33/10}$ for
dimensions $b^2,b,b$. The bidegree argument of
[the spectral verifier](SPECTRAL-PATH-COUNTS.md#3-gate-accounting)
gives this form, allowing a constant factor since the exponent
gap is strict. Use rank padding to have $r>b^3$.
Clear the fixed denominators to compute a fixed integer multiple
$D$ of the block product.

Round $h$ up to $b^j$ and pad by zero entries. The block side
of length $b^{2j}$ splits into $b^2$ parts while each short
side splits into $b$ parts. At every level the child problem
therefore has the same shape with $j$ decreased by one.
Recombination gives $D^j$ times the result. The linear maps
have fixed integral coefficients, so all entries at every
level, including partial sums and products, have $O(1+j)$
bits. The cost recurrence in scalar operations is bounded by
\[
        T(j)\le rT(j-1)+O(b^{3j}),
\]
since each of the three matrices has at most $b^{3j}$ entries
and all block counts are fixed. Thus $T(j)=O(r^j)$. All
Boolean overheads at $O(1+j)$ bits, including exact final
division by $D^j$, fit the strict exponent gap. Constant
multiples in the dimensions are handled by increasing $h$
by a fixed factor before padding.

## 2. Applying it to the actual rectangular arrays

In §§1–3 of the spectral proof let $n'=O(m)$ be the padded
graph size, $H=\lceil\sqrt{n'}\rceil$ and $d=O(H)$ the
number of correction columns. The coefficients of
$B=M V$ are integers of absolute value at most five.
Represent each short signed input integer by its binary
magnitude digits multiplied by its sign. This is an
$O(H)$-column matrix of entries from $\{-1,0,1\}$.
The two products are of shapes
\[
 \begin{array}{c|c|c}
 &\text{left dimensions}&\text{right dimensions}\\ \hline
 Bc & n'\times d &d\times O(H)\\
 B^\top\widetilde w &d\times n'&n'\times O(H).
 \end{array}
\]
The opposite orientation has the same dimensions. Apply
§1 directly. There is **one** rectangular multiplication
per displayed product, rather than a product for each
of the $O(n'/H)$ square blocks. Its cost is
$O(H^{33/10})=O(m^{33/20})$ gates.

Each output digit sum has magnitude $O(n')$. Recombining
by powers of two costs $O(n'H\log^2(n'+2))$ gates or less:
split by sign and by digit position modulo a common width
$O(\log(n'+2))$ that holds one magnitude. The shifted
digits in each such class have disjoint bit positions.
Compute the signed linear combination by adding the class
words. The correction tables, dyadic products and final
scalar extraction from the cited proof fit the new bound:
\[
 O(H^{3+1/32}+H(n')^{1+1/32}+n'H\log^2(n'+2))
                              =O(m^{33/20}).
\]
All accepted-witness tests and combining and extraction
identities remain literally the same finite-integer
functions. The two universal induction steps and the
identification with path counts use their truth on all
assignments to the actual bit laws. No claim that PA
verifies the rectangular multiplication exponent or the
external choice of a singular basis is needed.

## 3. Original PA cost

Write $L=\lceil\log_2(m+2)\rceil$. In
[the one-row accounting](SPECTRAL-PATH-COUNTS.md#5-repricing-the-original-one-row-tests)
replace the width parameter $m^{17/20}$ by $m^{5/6}$,
rounded upward. The number of groups or exact restarts
is $O(m^{1/6})$ and the numerical calls together cost
$O(m^{109/60})$, since
\[
                    33/20+1/6=109/60<11/6.
\]
The local sign-preserving scans and near comparisons
cost $O(m^{11/6}L)$ and the wide connections are smaller.
Keep the first-difference band width $m^{1/6}$, heavy
threshold $m^{1/3}$ and sampling threshold $m^{2/3}$.
The wide and short advice each cost $O(m^{11/6}L)$.
Grouping the bands in batches of total width $O(m^{5/6})$
uses $O(m^{1/6})$ exact restarts and the same scan price.
This gives $O(m^{11/6}L^2)$ units with the earlier
verification and guard costs.

The [simultaneous literal price](SPARSE-FORK-BLOCKS.md#4-assembly)
is $O(m^{11/6}L^5)$. The same bounded number of verification
families and an identifier factor $O(L)$ give a written charge
$O(m^{11/6}L^6)$. Substitution of the packed
$m=\Theta((k+2)/\log(k+4))$ proves (1).
The [one-way quotation transfer](QUOTATION-TRANSFER.md)
again suffices for the corresponding other numberings.
The bound can be applied at the actual reflection cutoff
$R(k,n)$ instead of $k$, since the eligible set is unchanged.
The earlier lower comparison of order $R(k,n)$ is still of
a different power. The general nonaligned positional formula
bridge is not improved by this step.

## 4. Verification

Run `python -B verify_rectangular_digits.py` and
`python -B verify_spectral_paths.py`. The former checks
both rectangular shapes, padding, signed digit recombination
and integer scaling on a small recursive example. It uses
elementary block products. The replay covered 96 products
and 5,884 signed outputs, including the magnitude $2^t$
on a negative input, and 1,252 scaled outputs. The
asymptotic rank bound comes from the cited work.
The latter checks the witness arithmetic. Neither script
produces a complete PA proof file.

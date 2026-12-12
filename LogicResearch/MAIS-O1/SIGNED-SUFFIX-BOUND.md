# O1 — a power saving for unrestricted signed suffix jobs

Consider [independent suffix pairs](INDEPENDENT-SUFFIX-PAIRS.md#1-the-circuit-problem).
There are $O(m)$ arbitrary **internally prefix-clipped**
stream rules, shared labels, jobs and signed addition
nodes for true cuts, with $m\ge2$. Use $L=\lceil\log_2(m+2)\rceil$.
The activation bits are arbitrary independent inputs.
Keep the original priority of the first side on ties,
the first-side flips strictly before the winner and
the whole aligned parity on a miss.

**Literal theorem.** All these jobs admit ordinary
Boolean gates interleaved with a bounded number of
[literal output layers](LITERAL-PAIR-FORMULAS.md) of
total size
\[
                            O(m^{19/10} L^5)                  \tag{1}
\]
in finite-slot units. This includes the output-graph
totality charge under the stated PA implementation.
There is no further nonnegative length, clipping, turn,
rank, span, or depth condition. In particular the result
is uniform over the compressed witnesses. The bound
here is for literal formulas with fragment abbreviations.
It does not bound the ordinary bounded-fan-in circuit
minimum $S(m)$ by (1).

**Conditional proof-length consequence.** Use the
[aligned implementation and PA template assumptions](CIRCUIT-INTERFACE-CONVERSION.md#1-parameters-and-statement).
These include the literal abbreviation and token conventions,
the all-tautologies rule, the arithmetic laws for the
original syntax and single-row verification, PA-provable
equivalence of the provability predicates and fixed-width
character coding of formula quotations. With $K=k+2$,
$\lambda=\log_2(K+2)$, they give
\[
         F(k,n)=O\big(K^{79/40}\lambda^{41/40}\big)            \tag{2}
\]
uniformly in $n$. This replaces the previous additional
conditions on the actual simultaneous syntax jobs.
It leaves verification of the underlying implementation
hypotheses separate, including the numerical bridge in
other codings. Neither (1) nor (2) is a matching joint
asymptotic for the original problem.

## 1. The interface supplied by exact dispatches

We check the substitution carefully since the ordinary
table length and origin have changed. The
[signed sampled-table theorem](SIGNED-STRIDED-LOOKUP.md)
replaces the conditional construction of
[the strided proof, §2](STRIDED-PATHS.md#2-a-table-that-carries-a-right-turn-sum).
For each root $v$ a read at $A_v+Jp+z$ in a common
ordinary word returns $U[z+d_v(p)]$ where $d_v(p)$
is the sum of the true right weights along the clipped
path to $p$. The index in the common word is valid
whenever the original read is valid, $z\ge0$ and
$0\le p<|v|$. Supply $U$, $H=|U|$ and the weights
and their complements in $H$ by ordinary graphs.
The additional price is $O(m^{7/4}L^3)$ and all
$A_v,J$ are nonnegative graph outputs, $J>0$.
We need no assertion that the common word ends just
after the addresses for any one $v$.

For a bit of the true letter use the terminal version.
For strict prefix parity take two copies with different
incoming parity as in the strided proof. The right
copy uses the parity of the **retained** left prefix,
a static bit. The true coordinate still enters with
one common stride. There is no nonnegative-graph
request for the retained length itself.

### Selecting path digits in the longer interval

Use [the right-turn construction](RIGHT-TURN-TABLES.md)
on an interval $Y[p:q]$. The group size there is
of order $m^{3/10}$. Let $a$ denote the number of
binary digits including spare positions, $s(i)$ the
digit for join $i$ and $d$ the true turn mask.
For the [five Thue–Morse probes](SHIFTED-LITERAL-DIGITS.md#2-reading-a-digit-using-the-same-table-for-every-scale)
use a word of length $2^{a+4}$ and weights $2^{s(i)}$.
All weights and complements have a linear graph.
The new probe uses row base $A_v+Jp$ and the same
column offset $t2^e$ as in
[the selection proof](STRIDED-PATHS.md#3-eliminating-the-static-mask-numbers).
Thus all needed bits at the chosen group and the
actual winning fork are available with that proof's
other charges unchanged. The signed graph of the
true $p$ is copied with unit $J$ just once per
fixed construction. The terminal and empty cases
are handled directly as in the original jobs.

### Scaled reads at the longer winner

Let $T$ be the relative longer-side hit position. We
will read $O(m^{1/10}L)$ ordinary image bits per job
at positions $A+K_0 T$ with a common positive stride
$K_0$ in each call. Include the nonnegative graph for
$K_0$, the ordinary image grammar and the offset graphs
at their own cost. On used branches $A\ge0$ and
the address is valid. The first-letter case uses
just $A$.

In the [subset-sum construction](RIGHT-TURN-TABLES.md#2-reading-a-subset-sum-in-a-literal-table)
the original word $U$ is a concatenation of these
ordinary images with a final zero. Its length comes
from its **ordinary grammar**. Use the scaled lifts of
$K_0L_i$ modulo $|U|$ from
[the two-orientation proof](STRIDED-PATHS.md#3-eliminating-the-static-mask-numbers).
For a true winning fork $k$ and offset $t$ in its
right sibling, the target address within $U$ is
\[
            a_X+A+K_0\left(-p+L_k+t+\sum_{i>k}d_i L_i\right),
\]
where $d_i$ are the rule bits of $d$ and $a_X$ is
the image origin. All ordinary image lengths and
origins can be generated jointly by length recurrences
and prefix sums. The price of an image is charged
once even when different jobs use the same word.

After the subset construction each selected read is
in a group table of length $2^a\widehat J$, at
\[
     \widehat J d+
     \widehat J 2^{b_g}\operatorname{slot}(k)+\widehat S+
                            a_X+A-K_0p+K_0 L_k+K_0 t .         \tag{3}
\]
The symbols $\widehat J,\widehat S,b_g$ are respectively
the subset stride, weight sum and location of the spare
digits for group $g$ in that construction. Importantly,
when making a dictionary for (3), prepend **$K_0 2^{m+1}$**
blank letters, increasing the exponent by a constant
factor if necessary for the original number of rules.
This dominates $K_0 p$ by doubling and uses $O(m)$
additions from $K_0$. The earlier suggestion of padding
by a sum of true root lengths is unnecessary here.

Let $O_g$ be the group table origin in this dictionary.
Apply the signed sampled-table theorem to the dictionary
using right weights $\widehat J 2^{s(i)}$.
Their complements are available by the powers up to
$2^a\widehat J$ and the remaining group lengths and pad.
The exponent $a$ still counts the true rule digits
and spare positions only. The offset $z$ for this call
is $O_g$ plus (3) without its first term. It is
nonnegative by the new padding. The validity of (3)
gives the upper bound on $z+\widehat Jd$.
The lookup in the finished word thus uses the
appropriate new $A_v+Jp$ in place of $\widehat Jd$
and includes $O_g$.

As in [the short-list and exceptional cases](RIGHT-TURN-TABLES.md#3-supplying-the-offset-within-the-winning-piece),
the remaining shifts are split between rows and columns
of the ordinary two-index padding, or supplied as one
static base and a whole-prefix marker for $t$. The
exceptional template is stretched with $K_0-1$ blanks
after every letter, using the known nonnegative graph
of $K_0$. This is done after computing the new period
from the **finished** words. The congruence of the
marker coordinate therefore gives the true $K_0t$
modulo that period. Every signed graph enters only
a bounded number of these transformations. In particular
none of the extra heights or strides needs a separate
binary spelling per job, group or image. The ordinary
graphs can have large expanded lengths. All static
choices of sets and positions are external, and
guarded-out addresses impose no requirement on their
returned bit.

## 2. Comparing the two hits

Use [the clipped exit theorem](CLIPPED-EXIT-ORDER.md)
with groups of size $B=\lceil m^{9/10}\rceil$ on the
shorter side. The first-code gap trees already give
nonnegative lengths using only powers of two and
the key grammar, independent of any true exit lengths.
For each group and bit use the dictionary on
$(m+2)$ copies described in
[the entry lookup](CLIPPED-EXIT-ORDER.md#3-reading-the-correct-entry-from-a-clipped-root).
The right-only weights and their complements there
are nonnegative ordinary graph outputs. The starting
adjustment is $a+f_{\rm root}$ in the notation of
that lookup, referring to the entry offset and the
all-left potential. Apply the **new** theorem to this
dictionary. Exactly the same structural choices are
made for every bit and group, all initial dictionary
lengths being equal. Thus the true relative coordinate
$T$ is read with a common $K_0=J$ and base
$A=A_v+a+f_{\rm root}$, with $A_v$ from the new
compiler. These are precisely the reads available in §1.

The score and first-occurrence flag decide equality
of the two paths in each common group. At the highest
disagreement the score comparison gives the order.
For parity, use the sampled strict parity word from
§1 for the original first side at its own aligned
start plus the winning relative position. This can
be a separate call for each orientation, including a
whole prefix as source. Its base includes the stride
times the true start and the new root base, with
the static preceding parity canceled. On ties keep
the first-side priority and on a double miss use
the static total aligned parity.

### Accounts

The shorter-side dictionaries cost $O(mB L^3)$ and
their sampled images cost an additional
$O((m/B)m^{7/4}L^4)$. The respective powers are $19/10$
and $37/20$. There are $O((m/B)L)=O(m^{1/10}L)$ reads
per job within the $O(m^{3/20}L)$ allowance of the
longer-side construction. Its own sampled calls need
a constant number of $O(m^{7/4}L^3)$ charges beyond the
given words. With $b$ of order $m^{3/10}$ the other
charges, omitting logarithms, are
\[
          m^2 b^{-1/3},\qquad m^{3/2}b,\qquad
          m^2/\sqrt b,\qquad mb^3 .
\]
These are all at most $O(m^{19/10})$. Their logarithms,
the static arithmetic graphs, the routing of short
fields, the table constructions and the auxiliary
literal totality steps fit the allowance in (1).
The number of literal layers is bounded. In particular
all descending-program levels of the signed theorem
are acyclic concatenations inside static **words**,
not additional arrays of arithmetic vector variables.
This proves (1).

## 3. From the jobs to a proof-length estimate

Here are the dependencies needed for this last step.
Use the [packed grammar and implementation](NEAR-QUADRATIC-CONVERSION.md#1-statement-and-implementation)
with $m=\Theta(K/\lambda)$, absorbing absolute constants
from the simultaneously used graphs into $m$.

1. The [signed field inventory](POLYNOMIAL-PATH-GUARDS.md#5-inventory-of-signed-static-fields)
   supplies the linear signed additive data. The
   [first-difference bound](FIRST-DIFFERENCE-BANDS.md)
   and [one-row interval verification](SAMPLED-BOUNDARY-PATHS.md)
   enter the arithmetic cost $O(m^{79/40}L^2)$ in units.
2. The [actual free, ordinary and stripped batches](INDEPENDENT-SUFFIX-PAIRS.md#3-removing-all-local-endpoints)
   have linear total parameters, including the masks
   formed from arbitrary candidate vectors. The extra
   adjacent-letter cuts require signed differences and
   static zero choices. These are allowed without
   further graph hypotheses by (1). No compressed
   description of a solution vector is assumed.
3. Replace the joint evaluator charge by the literal
   output graph of (1), using
   [literal one-row identification](LITERAL-PAIR-FORMULAS.md#2-using-the-list-in-the-arithmetic-proof).
   The only arithmetic comparison of the evaluator
   with local syntax concerns an arbitrary original
   row on independent candidate bits. Correctness of
   the externally constructed spelling gives actual
   propositional tautologies on the guarded bit laws.
   As in the [simultaneous argument](INDEPENDENT-SUFFIX-PAIRS.md#2-checking-simultaneous-recurrences),
   PA existence for the original triangular computation
   lets the same answers be imposed on the proposed
   vector. There is no multiplication by the number
   of arithmetic rows. This step needs the actual
   all-tautologies rule and the quoted finite-slot
   assumptions.
4. The aligned quotation and derivability assembly
   remain those of the cited reduction. The namespace
   charge is $O(L)$ per unit since the descriptions
   are polynomial in $m$. Thus the written bound is
   \[
       O\big(m^{79/40}L^3 + m^{19/10}L^6\big)
          =O(m^{79/40}L^3).
   \]
   The power gap is $3/40>0$. Substitution gives (2).

Equivalently one may replace $k$ in (2) by the actual
[reflection spectrum cutoff](README.md#what-the-last-available-reflection-length-tells-us)
$R(k,n)$, since the eligible sentences are unchanged.
Together with the earlier unconditional lower comparison,
this gives, in the indicated large-input region and
under the same assumptions for the upper bound,
\[
     cR(k,n)\ \le F(k,n)\ \le
       C(R(k,n)+2)^{79/40}
          \log_2(R(k,n)+4)^{41/40}.
\]
The exponent gap remains. In particular the bound does
not prove linear conversion, or establish the exact
joint growth asked in MAIS-O1.

## 4. Verification scope

Two independent AI reviews checked the new dispatch
proof and its use in the two-master argument. Both
identified the signed-root padding precaution included
in §1 and the need for a positive stride with only
terminals. The latter is ensured by a dummy row.
Run the following from this directory with assertions:
```text
python -B verify_signed_strided_lookup.py
python -B verify_strided_paths.py
python -B verify_right_turn_tables.py
python -B verify_clipped_exit_order.py
python -B verify_independent_suffix_pairs.py
python -B verify_literal_pair_formulas.py
python -B verify_signed_suffix_bound.py
```
The final script composes the two actual sampled dictionaries
and the subset-sum addressing. It checks 1,212 two-hit
orders and 115 strict parities, using 823 noninitial
composed reads. It supplies the fork and its within-piece
offset by direct scan to isolate the table composition.
The complementary scripts check the dispatch, group
selection, literal gates and true local rules.
These checks do not constitute a compiled Enderton
file or a Lean proof
of the arithmetic reduction. This is a research note
with no assertion of external acceptance.

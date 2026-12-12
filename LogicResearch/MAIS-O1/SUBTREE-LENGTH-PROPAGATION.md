# O1 — propagating strict length growth through a substitution

The replacement term may contain the variable being replaced.
For example, the induction step uses \(Sx\) in place of \(x\).
Requiring that the target have no free \(x\) would reject genuine
instances. The criterion below uses the local free bit **in the
source** and a comparison of two subtree lengths.

Use the [charged implementation assumptions](NEAR-QUADRATIC-CONVERSION.md#1-statement-and-implementation),
including literal free substitution without renaming, the Euler
spelling, the finite slot proof templates and the checked
name classes. Given the common parsing, projection and join
certificates, the additional charge for all substitution tests is
\[
               O\left(\frac{m^2}{\sqrt{\log(m+2)}}\right)
\]
PA units, conditional on the [single dynamic interval hit](DYNAMIC-INTERVAL-HIT.md)
and the other modules specified below. Here \(m\) bounds the size
of the packed grammar, static requests and records up to constant
factors. Each unit costs \(O(\log(m+2))\) written symbols. There
is no bound on the number of different substitution names other
than the one supplied by the grammar.

## 1. The criterion

Fix the source formula \(\alpha\), alleged target \(\beta\),
variable \(x\) and term \(t\). The question includes whether
\(t\) is free for \(x\) in \(\alpha\). When \(t=x\), test
literal equality of the formulas. Assume henceforth \(t\ne x\).

First require identical labeled formula projections, including
every quantifier and name and every relation label. Keep the
relation arguments as **separate leaves** attached to the
relation, one for each entire maximal term. This gives a common
tree of occurrences. Its internal edges come from the formula
structure and the edges from atomic relations to their term
arguments. No edge inside an argument is used. For each vertex
\(A\) write \(U_A,V_A\) for its full source and target subtrees,
including the actual terms. Use
\[
 \begin{split}
    K_x(U)&=\#\{\text{all nodes of }U\}
                  -\#\{\text{term-variable leaves named }x
                              \text{ in }U\},\\
    G(A)&=[K_x(V_A)>K_x(U_A)],\\
    H(A)&=[x\text{ occurs free in }U_A].
 \end{split}                                                     \tag{1}
\]
The subtraction counts **all** such leaves, including bound
ones. A binder contributes one node to the first count. The free
bit \(H(A)\) ignores binders outside \(U_A\). At a term argument
it just tests for an \(x\)-leaf.

Check the following requirements.

1. For each argument \(A\), if \(G(A)\) holds require
   \(V_A=U_A[t/x]\) by uniform term substitution. If it fails
   require \(V_A=U_A\).
2. For each argument \(A\) with \(G(A)\), no enclosing binder
   inside \(\alpha\) may bind \(x\) or a name occurring in \(t\).
3. At the root \(R\) require \(H(R)\Rightarrow G(R)\).
4. On **every** edge \(A\to C\) of the common tree require
   \[
                  G(A)\land H(C)\ \Longrightarrow\ G(C).         \tag{2}
   \]

These conditions are necessary and sufficient for correct
free substitution. When \(t\) has more than one node, ordinary
node counts can replace \(K_x\) throughout. The version in (1)
also handles single-node replacements such as zero or a
different variable, whose ordinary node counts do not force
strict growth.

## 2. Proof

A substituted leaf \(x\) of length zero in the measure \(K_x\)
is replaced by a term of strictly positive measure. Indeed a
term different from \(x\) has a root other than the leaf \(x\).
For a maximal term \(u\), its uniform substitution satisfies
\[
       K_x(u[t/x])-K_x(u)=\#_x(u)\,K_x(t),
\]
where \(\#_x(u)\) counts the \(x\)-leaves. This includes any
copies of \(x\) inside \(t\) in the calculation of \(K_x(t)\).
The substitution does not iterate on the inserted term.
For ordinary node counts the corresponding increment is
\(\#_x(u)(|t|-1)\), positive for an affected term if \(|t|>1\).

Suppose the substitution is genuine and free for \(x\). An
argument under a binder of \(x\) is unchanged. Elsewhere every
argument receives the uniform substitution. Every affected
argument therefore grows, and the free-for condition excludes
the other forbidden binders. This proves requirements 1–2.
The difference of lengths at any vertex is the sum of the
differences at its descendant arguments, including itself if it
is an argument. All formula labels are unchanged and the argument
subtrees are disjoint. Each difference is nonnegative. Thus
\(G(A)\) holds precisely when some free \(x\) of the **whole**
source is replaced below \(A\). This proves the root test.
If \(G(A)\) holds at a parent, there can be no binder of \(x\)
on the path from the root through \(A\), including \(A\).
Consequently every locally free \(x\) in a child is free in
the whole source, proving (2).

Conversely take any occurrence of \(x\) free in \(\alpha\).
It belongs to an argument \(D\). For every vertex on the path
from \(R\) through \(D\) this occurrence witnesses its local
free bit. The root test and induction with (2) give \(G(D)\).
Requirement 1 supplies the full uniform substitution there and
requirement 2 excludes capture. In particular this applies to
every free occurrence. Any argument protected by a binder of
\(x\) cannot grow by requirement 2 and is unchanged by
requirement 1. An argument without an \(x\)-leaf is unchanged
under either branch of requirement 1. With the common formula
projection this gives exactly \(\beta=\alpha[t/x]\), with
\(t\) free for \(x\) in \(\alpha\).

The argument edges in (2) are essential. For \(t=Sx\), changing
\(x=x\) to \(Sx=x\) gives growth at the atomic formula and
passes the per-argument comparisons. The edge to the second
argument fails (2). A test confined to edges between formulas
would accept this incorrect result.

## 3. Certifying the tests on a compressed proof

Use the [common syntax witnesses](BLOCKED-BINDER-CERTIFICATES.md#3-parsing-and-syntax-witnesses).
Store the fixed number of template cuts, names and actual term
witnesses per record. If a term field is required use that field.
For implicit instantiation with a genuine replacement, the term
has an occurrence in the target and its matched interval can be
annotated. In a vacuous implicit instance one may use a fixed
closed term. Check the witnesses and identity case by the usual
matching, sort and literal equality tests.

Formula projection equality uses total count and equal-rank
comparisons on formula openings. The fixed arities identify
the same parent, child and argument-slot occurrences in the
two projections. In a universal edge test give the matched
endpoints of the parent and one chosen immediate child on
both sides. Guard by the checked child relation, formula
ranks and argument slots. The parse and projection identities
supply corresponding endpoints for every real edge in PA.
The actual tests use a bounded number of boundary paths.
This also applies to an argument pair or a root on its own.

Lengths in (1) use the opening count and the
[dynamic additive count](DYNAMIC-ADDITIVE-COUNTS.md)
of the queried variable leaves on a subtree interval. A fixed
number suffices even in (2). Each costs
\(O(m^2\log\log(m+4)/\log(m+2))\) units. The unchanged
argument branch uses literal equality. For a growing argument
use the [weighted term test](BLOCKED-BINDER-CERTIFICATES.md#4-binding-and-term-substitution)
with ordinary preorder ranks, giving each \(x\)-leaf weight
\(|t|\) and each other opening weight one. These positive
weights are separate from the length measure (1). The prefix
weight is computed from two additive counts and a product.
Check the total, then use the universal source opening and
offset test to check every target symbol. Lengths agree
before this comparison is used, and the weighted ranges
partition the target. A bounded number of \(O(m)\)-bit
products fits the charge by the two-block product construction.
For requirement 2 universally query any enclosing binder with
its matched endpoints and, for a name in \(t\), a variable
leaf occurrence in \(t\). Forbid the corresponding coverage
of a growing argument. Existence of a forbidden binder would
give exactly such a query. No protection bit of an arbitrary
atom is needed.

### The local free bit on a dynamic formula child

For an argument, \(H\) is a positive additive count test. For a
formula subtree use the [competing events](COMPETING-FREE-EVENTS.md)
on the Euler joins. For the single input \(x\), obtain the
correct free bits of all outermost trees \(W_X\) created at
joins by the simultaneous job equations in that note. Those
equations have witnesses for every name and any satisfying
guesses give the true bits. Set the stop labels active on
binders of \(x\) and the success labels active on earlier
trees with free bit one.

An arbitrary matched formula subtree has a join \(X=YZ\)
at which its first and last tokens split, and an index
\(0\le s<j\) on the matched chain of that join. These are
**query variables** for a child in (2). Supply its occurrence
origin, the two boundary paths and the local unmatched ranks
as in [the subtree description](COMPETING-FREE-EVENTS.md#1-a-subtree-beginning-inside-a-join).
Existence for every genuine pair follows by taking the lowest
common concatenation of its two token occurrences. The
guard verifies the occurrence and the ranks using only the
name-independent bracket computations. The verified
[forest update](NEAR-QUADRATIC-CONVERSION.md#51-fragment-invariant-and-both-boundary-updates)
gives the offsets \(u,v\), match count \(j\), last-node
opening and the two bottom forests. With the above activations,
ask for the first hit on each of
\[
             U_Y[u+s:u+j-1],\qquad V_Z[v+s:v+j-1]
\]
in half-open slice notation. This uses a fixed number of
[single dynamic interval queries](DYNAMIC-INTERVAL-HIT.md)
with a hit flag and, on a hit, its position and event label.
Compare positions relative to the respective starts. Return
one for a winning success and zero for a winning stop. A
nonfinal chain vertex is unary with no side child or has
at most one side child and is not a binder. Thus no conflicting
events occur at the same position. On two misses use the
last node evaluated with its supplied children by the ordinary
free-bit rule. This includes \(s=j-1\) and a binder or variable
leaf at the bottom. The same calculation works at the root.

By the competing-event identity this gives precisely \(H\)
for the queried subtree, independently of all binders above
it. Any path and hit witnesses used as guards here must exist
for the actual inputs, as supplied by the cited modules. The
universal implication uses the consistent outer-tree bits
and the certified hit results. It imposes (2) on **one**
arbitrarily chosen edge. There is no collection of a separate
dynamic query for every expanded child. PA generalizes over
the verified endpoints and applies the fixed finite path
induction of §2.

### Quantifiers, costs and induction instances

The record index, requested occurrence, incoming label, name
class and position parameters in these tests range over one
fixed set of universal templates. In particular the activation
name is constrained to equal the variable of the selected
substitution. The same gate laws apply to all assignments.
Use the [finite slot proof](NEAR-QUADRATIC-CONVERSION.md#23-from-bit-gates-to-pa-proofs)
for the guarded implications, including the actual equalities
of the shared bit inputs. The occurrence and path existence
statements above prevent the guards from dropping a required
case. All syntax and stream tests have a bounded number of
simultaneous queries. The full-list free bits, the two dynamic
hits and the common name-independent tests each cost
\(O(m^2/\sqrt{\log(m+2)})\) units under the stated assumptions.
The bounds for the remaining arithmetic are no larger. This
proves the conditional cost claim.

For induction, check the repeated formula parts, the binding
variable and the outer schema by the fixed template. Apply
the criterion to the displayed zero and successor instances
of the same body. For \(t=0\) the measure \(K_x\) increases
by one per replacement. For \(t=Sx\) either measure increases
by one, even though the resulting argument still contains
\(x\). The exterior quantifiers of the schema are outside
the tested source body. Quantifiers of that body shadow \(x\)
in the usual way. These are two uses of the same universal
templates across all induction records.

## 4. Finite check and scope

Run `python -B verify_subtree_length_propagation.py` from this
directory. The replay compares the criterion with recursive
free substitution on 34,500 candidate pairs, including 20,003
nonidentity cases with \(x\) in the replacement, 6,986 successor
cases and 4,456 zero cases. Six negative controls independently
remove the root test, an internal or argument edge condition,
the growing-term substitution check, shadowing or capture
protection. Each omission admits its designated counterexample.
The replay takes subtree counts and local free bits directly
from trees. It tests the logical reduction and does not generate
a PA proof or verify the circuit cost by execution.

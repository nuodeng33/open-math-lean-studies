# O1 — editing two multiplication signs through substitutions

Use the actual file conventions and the two spellings of
[the quotation edit](QUOTATION-EDIT.md). The following test
allows a substitution to create the entire quoted numeral
even at a site where it has to change. It tracks the
**operations**, with no requirement to find the numeral
literally in the source of a substitution. It also permits
leaving any prescribed fixed number of low digits intact.

Suppose a file of length $k$ proves
$D(P)=(\Box P\to P)$, and write $t=\ulcorner P\urcorner$.
Number its multiplications by $2$ from the outside, starting
at zero. This is least significant digit first. The same
digit positions are used at all designated copies of $t$ in
the provability template. Fix a constant $b\ge2$ and take
any two different positions $i<j<b$. For the proof below
assume the numeral has at least $b+2$ digits after the
innermost base. With the ordinary direct formula coding
there are only finitely many shorter exceptions.

## 1. A finite library of target values

Let $N=\#P$. For the fixed proof system and $b$ form a
finite list as follows. For every residue class modulo
$2^b$ containing the code of a provable sentence of code
at least $2^b$, fix **one** such theorem $Q$, its code
$c$, and one PA proof of $\Box Q$. One may use the least
code in the class. A class with no such theorem is not
used. Only existence is needed. There is no requirement
to decide absence in any class. For a given input one can
also enumerate ordinary proofs until finding a representative
and a proof of its box. The input class is populated by
Löb's theorem applied to the original proof of $D(P)$.
This use of qualitative Löb does not assume a length
bound on any direct proof of $P$. To ensure the search
has a uniform length price one may fix the enumeration
and always take its first matching pair. There are only
finitely many possible pairs for fixed $b$.

Write $\nu=N\bmod 2^{j+1}$. The number
\[
                    d=(c-\nu)/2^i
\]
is a nonnegative integer since $i<j<b$, $c\ge2^b$ and
$c\equiv N\bmod 2^b$. Both $d$ and $c$ are bounded by
constants depending on this fixed library. Set
\[
 v=\left\lfloor \nu/2^{i+1}\right\rfloor,\qquad d'=d+v.
\]
We will use three possible actions on an occurrence of multiplication:

* leave the term unchanged at its head,
* replace $2\cdot z$ by $\overline{d'}+z$,
* replace $2\cdot z$ by $0\cdot z$.

In every case edits farther inside the remaining arguments
are carried out too. The last two actions are allowed only
when the original first operand is literally $SS0$. They
will be called addition and zero respectively. They change
just a fixed initial string and leave the final close in
place. There is no change to the outside successor or
addition in a digit constructor.

Give action addition to position $i$ and zero to position
$j$, keeping all other heads of $t$ before $j$ unchanged.
Indeed position $j$ makes its digit value just that bit.
At position $i$ the digit operation now adds the fixed
constant $d'$ before applying its bit. With the unchanged
outer positions the result is $\nu+2^i d=c$, since at position $i$ the
argument is $v$ and the change from $2v$ to $d'+v$ is $d$.
All heads inside the argument killed by the zero action can
have arbitrary permitted actions. For a PA derivation of
the equality to $\bar c$, prove the identity with a single
variable in that innermost argument position, using
$0\cdot x=0$ and fixed ground arithmetic on the bounded
part of the numeral. Specialize at the actual closed term.
This costs only a fixed proof template plus the spelling of
one term per designated copy. A direct numerical conversion of $P$ is unnecessary.

## 2. Testing links between operations

The vertices may initially be all multiplication occurrences
in the expanded proof. A vertex is frozen at the unchanged
action if its left operand is not the literal $2$. Link
vertices to require equal actions. The following specifies a
sufficient test for the chosen witnesses of the proof lines.

* Link the corresponding heads in copies of each schematic
  formula that must stay identical. For MP these are the
  antecedent and consequent against the two referenced
  formulas, respectively. For Gen link the body with its
  referenced input. In a propositional tautology link the
  copies of each identical exposed propositional atom within
  that instance. For generalization prefixes use the test
  on the matrix. For quantifier distribution and vacuous
  generalization link the repeated formula slots.
* In $F[r/x]$ link **every** multiplication from $F$ to
  its corresponding head after substitution. For each
  multiplication in the inserted term $r$ link all its
  copies at the free sites. Include an explicit witness
  field if required. There is no other restriction on new
  quoted numerals. Use the same operation links for the
  base and step instances of induction and the repeated
  induction formula. The prescribed terms $0,Sx$ have
  no multiplication heads.
* For variable equality replacement link corresponding
  heads on the two sides. Variable reflexivity has none,
  and for term reflexivity link the two term copies.
  Freeze the fixed multiplications in literal nonlogical
  PA axioms. When direct term instances of those templates
  are permitted, keep the fixed heads frozen and link the
  repeated term slots.
* In the final line prescribe the two actions of §1 in
  every designated $t$, freeze all other heads there above
  the killed argument, and freeze the rest of the line,
  including the target. We can always freeze the killed
  arguments too if desired. The more permissive version
  allows changes below each zero.

Each connected component must have at most one prescribed
action, counting frozen as a prescription. When this
holds assign it that action, or unchanged if free.

This suffices for a literal proof. The only term region
discarded at a changed head is a closed $SS0$, and it
has neither a variable nor any multiplication below it.
Thus a matched edit preserves every variable occurrence
and every substitution site. For a linked pair of heads
coming from a formula and an instance, either both
are unchanged at the head, or **both originally had**
the same closed coefficient. In the second case their
edited coefficients and operators agree without any
substitution there. Recursing into the remaining arguments
gives the literal instance with the common edited term.
In particular an insertion that **creates** a coefficient
$2$ at a previously ineligible head cannot authorize
changing that head. This is enforced by the link to the
frozen source. Binding and free-for conditions persist.
The propositional and repeated-slot tests preserve all
needed identities, and the allowed axiom and inference
rules therefore still apply.

The final antecedent is the provability template with
closed terms each provably equal to $\bar c$, possibly
different in their killed arguments. As in
[the closed edit](QUOTATION-EDIT.md#3-why-the-edit-preserves-compression),
use the fixed proof of $\Box Q$, the fixed template
equality laws and these term identities, followed by MP.
Only a fixed number of substring cuts is needed on the
**edited** last line. Equalities have been proved for
the new terms. No assumption is made that they are equal
to the original quotation.

## 3. Pricing a successful test

Without a compression condition, colouring occurrences
of equal arithmetic operations separately could produce
a large proof. Here are two precise price rules.

**Occurrence price.** Pack the input proof into $m$
binary token nodes with a retained record count also
bounded by $m$, where $m=O((k+1)/\log(k+2))$ as in
[the previous test](QUOTATION-EDIT.md#3-why-the-edit-preserves-compression).
For every token position assign the opening replacement
there if edited, erasing the other tokens of the old
opening through its constant. Each such edit covers a
bounded number of tokens and no two edits overlap.
For each input node $X$ let $v_X$ count distinct edited
images of the token positions in an occurrence of $X$
over the required fields. Put $V=m+\sum_X v_X$.
The output proof costs $O_b(V\log(V+2))$ characters:
create each required image once as a join of two images
from one representative occurrence. A constant number
of substring extractions, the fixed templates of §1
and §2 and all references fit the same charge.
The arithmetical inputs and external graph may be
enormous. This price uses only the printed proof.

**Uniform linear test.** Fix $h$ and $r$ independent
of the input length. Use the local indices of
[the previous test](QUOTATION-EDIT.md#1-a-local-index-and-a-closed-edit)
at the actual multiplication head. Freeze indices above
$h$. Choose at most $r$ opening strings as follows.
A string starts with the multiplication tag and its
literal left operand $2$, followed by any number of
digit openings along the right argument, through the
last multiplier's left operand. The intervening digit
openings include the actual outer successor or addition
wrapper when present. These are **prefixes**, ending
just before an arbitrary remaining term. They may have
unbounded length, and are chosen externally for the file.
At each head take the index together with the answers
to whether the spelling there starts with each of these
strings. Link vertices having identical such data.
One can also freeze all heads passing no test.
Any success now gives
\[
                           \ell(P)=O_{b,h,r}(k+1).             \tag{3}
\]

Indeed fix an input grammar node and one of the
$r$ tests. For starts inside it with the whole test
string contained in it, the match is determined by
the node. Consider starts of index at most $h$ in
some occurrence of the node that match this test
but need letters beyond the end. Take the earliest
possible such start over all occurrences of the node.
From there to the end the node agrees with a prefix
of the test string. The filtered sequence of that
prefix starts with a binary token and contains no
$FF$. It has no relation reset. Every later eligible
start is therefore among the first $h+1$ retained
tokens of that segment, since each multiplication
itself is retained. There are at most $h+1$ candidate
positions, even if the string tested has a very
long periodic opening. The same reasoning with an
extra bounded allowance covers a cut within a lexical
token, or use the token packing first.

Consequently the incoming index state and
$O(r(h+1))$ match bits determine all the actions
starting in the node. A bounded prefix of the node
may also be affected by a head starting earlier,
with only a bounded number of such patterns.
Thus $v_X=O_{b,h,r}(1)$ and the occurrence price gives
(3). Tag choices can be made on the graph externally.
Neither the tests nor any arithmetic assertion about
the extended graph enter the proof as axioms.

### The obstruction on a superlinear sequence

For fixed $b,h,r$, every sufficiently late file of
length at most a given constant times $\rho(P)$ on
a sequence with $\ell(P)/\rho(P)\to\infty$ must
therefore fail the uniform test **for every** choice
of the prefix strings, pair $i,j$ and witnessing schema
instances. One can take $h$ large enough at fixed $b$
that every one of the first $b$ multiplications at
every designated occurrence has index at most $h$.
Indeed add at most $3b$ retained tokens to the bound
for the start of a quotation in §1 of the previous test.

For a fixed set of links there is a concrete way to
see the restriction. At each level $i<b$ collect all
components containing its copies in the final quotation
slots. Keep separately the components already frozen
by all non-slot requirements and the fixed rest of
the final line. In any initial segment of the $b$
levels call $i$ available there if its collection
is disjoint from the frozen components and from
the collections at **all other levels in that segment**.
Two such levels in the same segment suffice. Choose
the earlier for addition and the later for zero.
Disjointness ensures that no unwanted action occurs
through the second level in any designated slot.
Links beyond the segment only affect killed arguments.
Thus eventually every initial segment has at most
one available level. Testing only the earlier levels
of each candidate separately would fail. In a single
slot with successive component IDs $(A,A,B)$, levels
zero and two are both first visits, yet the addition
at zero would also change level one.
This is a statement about syntactic ties, not a length
lower bound from failure of any one test.

### A newly formed quotation need not obstruct this version

For example make a schematic instantiation with $F(x)$
obtained from $t=0$ by replacing the innermost base zero
of $t$ by $x$. Substitute $0$ for $x$. At the result's
left term the closed test of index zero has to freeze
the whole quotation. In the operation test every head
on the digit chain has simply been copied, with the
same filtered index and the same answer on every
opening test ending before the base. Editing the two
heads therefore preserves this instantiation, even if
both are required to change. This illustrates the local
difference between tests. It does not assert that every
other line of an arbitrary proof is compatible.

Run `python -B verify_operation_links.py` for finite
checks. There were 8,184 two-head edits across a
substitution, 24,562 additional edits in killed arguments,
4,787 permitted pairs in 5,000 component tests, and
2,010 overlapping-prefix tests. The component test
includes the $(A,A,B)$ regression.
This is a classical file transformation under
the indicated spelling assumptions. It does not settle
the unrestricted overhead or implement a full PA checker.

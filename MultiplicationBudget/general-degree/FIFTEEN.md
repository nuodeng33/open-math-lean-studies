# The algebraic boundary at fifteen products

**Theorem.** In the [MF-25 model](TYPICAL-COST.md), starting at
$1,X$ with free real linear combinations and no intermediate degree
cap, the largest degree with a nonempty real open set of outputs is
$$
                        D(15)=200.
$$
In particular $160\le d(15)\le200$ by [the real construction](STRIDE-15.md).
This does not assert density at 200. The successive differences of
$D$ from 12 through 15 are $22,24,26$, so in this range the second
differences are 2. No extrapolation of these increments is used.

This is a computer-assisted classical proof. The
[degree-200 chart](DELAYED-FRONT.md) gives the lower bound. Its full
coefficient determinant is 242 modulo 257 at an integer point with
nonzero leading coefficient. Both coefficient differentiation and the
separate evaluation calculation were [rerun](terminal-fifteen-replay.txt).
The upper bound uses integer degree records and seven terminal
arguments. No root search in real parameters is used.

## 1. Reduction to short lists

Suppose an output of degree $r\ge201$ has $r+1$ algebraically
independent coefficients in characteristic zero. The field-point
argument of [ROBUST-GROWTH §1](ROBUST-GROWTH.md) shows that excluding
this is enough, even to prove a rational coefficient obstruction in
each such degree. We may also start with an independent real point
of an open image. There must be fifteen productive gates, since
fourteen give at most $14^2+1=197$ by normalized counting.
The final new pivot is at most $r$, or it would not be used.

Use [BELLMAN §§1–4](BELLMAN.md) and the ordering and terminal
bounds of [WINDOW-CUT](WINDOW-CUT.md). Write $V_j$ for the space
after gate $j$ and $P$ for its decreasing list of **positive**
pivots. There is a monic reduced vector $Y_d$ for each pivot
$d$, with zero constant and other pivot rows zero. The symbol
$(a,b;z)$ records the factor degrees and the new pivot after
reduction. If the charge of gate $i$ is $q_i$, its space costs
at most $2(i-1)-q_i$ parameters over the preceding space. Put
$e_j=\sum_{i\le j}q_i$. In particular
$$
 \operatorname{trdeg} V_j\le j(j-1)-e_j,\qquad
            e_{15}+r+\#\{d\in P_{15}:d>r\}\le226.                 \tag{1}
$$
The left side in the second inequality uses the charges for this
specific history. We can put the program in the order
$z_i\le a_{i+1}+b_{i+1}$ by adjacent exchanges and count in that
order.

The [C++ scan](prefix_window.cpp) uses the original transitions,
growth bound and reverse tests from [window_cut.cpp](window_cut.cpp).
The additional truncation is proved in §2. It runs with minimum
201, without a preselected upper target. The
[complete output](prefix-window-15.txt) contains these counts.

| Degree | Last choices before the reverse test | Remaining |
|---:|---:|---:|
| 201 | 49,134 | 142 |
| 202 | 8,767 | 1 |
| 203 | 857 | 0 |
| 204 | 42 | 0 |
| higher | 0 | 0 |

Each remaining record specifies the fourteen-gate degree set, the
last transition and the target degree. It does not specify a unique
program or even a unique chronological degree history.

[The terminal verifier](terminal_fifteen.py) starts afresh at each
record, without using any cheapest representative of an earlier
state. It restores all possible histories by deleting a candidate
last pivot in every way, trying all entering edges of the previous
degree set within the residual budget, and continuing to $\{1\}$.
It uses [the Python recurrence](bellman.py) and
[the predecessor routine](synthesize.py). A sorted list in increasing
order must have entry at position $i$ at most $2^i$, indexing
from zero, since the first $i$ gates already give $i+1$ positive
pivots within this cap. This justifies the early size test there.
After the ordering condition the verifier retains **598** histories.
Each individual exclusion below is applied to every history with the
indicated data. The code checks all shape, loss and dimension
hypotheses. It fails on an unclassified history.

## 2. A bound on how far back in the pivot list the suffix can reach

Let there be $n$ positive old pivots $d_0>d_1>\cdots$,
$t=16-n$ products left, and $B=226-201-e$ units available,
where $e$ may underestimate the prefix loss. We use the new
bound only for $n\ge10$ and $0\le B\le12$. Put $X_*=d_0$,
$\delta=r-201$ and use the [jump function](BELLMAN-JUMP.md)
$g(2u)=2^u,\ g(2u+1)=3\cdot2^{u-1}$ for nonnegative arguments.
Let $H$ be the largest $s\ge0$ with $X_*g(s)\le201$, taking zero
if $X_*>201$. Set
$$
              J=\min(B,\max(0,B-2t+H+3)).                         \tag{2}
$$
**Claim.** Every remaining nonfinal charge is at most $J$. The
final charge is at most $J+t-1$.

Call a new pivot high if above $r$. Suppose $b$ new high pivots
are added and $h\ge b$ are high at the end. The final step is low,
so $b\le t-1$. By [WINDOW-CUT (3)](WINDOW-CUT.md) a high input on
that step would cost at least 15, which is impossible. Hence its
charge is at least $2h$. We have
$$
 G=\sum_{\rm low}(2-q_i)_+\le H+\delta,\qquad
                       B\ge\delta+h+\sum q_i.                     \tag{3}
$$
Indeed, after a high pivot appears there is no gain at a low step.
Two low inputs cost at least two and a high input costs at least
the number of old positive pivots. Before the first high pivot
a gain of two at least doubles the maximum, and a gain of one
multiplies it by at least $3/2$ since the second maximum is at
least half the maximum. Thus, when $X_*\le r$, $X_*g(G)\le r$.
Beyond 201 each next jump costs more than one degree, proving
the first bound in (3), including $201<X_*\le r$. If $X_*>r$
there is no gain.

Remove any one nonfinal step. The remaining low charges total at
least $2(t-b-1)-G+(2h-2)_+$ using the final excess.
The removed charge is therefore at most
$$
 B-2t+H+2+2b-h-(2h-2)_+\le B-2t+H+3 .
$$
Removing the last step instead bounds its charge by
$B-2t+H+2+2b-h\le B-2t+H+2+t-1$. Each charge is at most $B$,
proving the claim.

Enter the projection when $J<n$ and $J\le9$. Keep the first
$J+1$ positive pivots. If a charge is $q$ strictly below the
retained length then both heads are visible and $z\ge a+d_q$ by
WINDOW-CUT (3). Thus $z$ lies strictly above the last visible
entry. Repeated raw degrees and all forced higher rows are visible.
On inserting $z$ the retained length increases by one before any
new truncation. The discounted transition price used in the window
is the same as in WINDOW-CUT §2. It can only overestimate the
remaining allowance.

Here the local $J$ need not decrease at each recursion. At depth
$s$ the retained length is
$\min_{0\le i\le s}(J_i+1+s-i)$ over the earlier projections,
including the current one. Each earlier bound still applies to the
actual remaining charges. For a nonfinal step use $q\le J_i$ for
each $i$, and at the final step $q\le J_i+s-i$. In both cases the
current charge is strictly below the retained length. This proves
the induction, including the terminal readout test.

The flag `need_top` checks the next raw sum against the preceding
new pivot when it became a new maximum, as required by the adjacent
exchange order. With one gate left and $d_0<201$, only a fresh
sum at least 201 is possible. That shortcut uses only the two
input losses. Cache keys include the positive visible list padded
by zeros, the actual count $n$, the allowance and this flag.
The entire key must agree before a stored answer is used.
Replacing a colliding entry has no mathematical effect.
Mode 15 disables (2) and the extra order test in the projection,
using the original $B+1$ rule only when $B<n$.

A second full scan in that mode exposed respectively 86,032,
11,288, 890 and 42 final choices before the reverse test.
The [wide scan](prefix-window-15-wide.txt) returned the identical
set of 143 records, including the complete pivot list and last
transition in each case. This checks the additional truncation.
Both computations share the transition and reverse-test code.

## 3. Terminal arguments for extreme high degrees

In these cases the two final steps are $(a,a;2a),(a,a;r)$,
where $a>r$. Let $T=Y_a$ be the top direction of $V_{13}$ and
$b$ the next pivot below $a$.

**Remove a product, 33 histories including the only one at 202.**
Here $2b\le a$. Normalize factors to be monic and remove constants
by old readouts. Since the last inputs have degree $a$, they
cannot use the degree $2a$ from the preceding step. The terms at
$2a$ must cancel. Up to a scalar and an old readout we have
$$
        (T+u)(T+v)-(T+s)(T+w)
            = T(u+v-s-w)+uv-sw
$$
with $u,v,s,w$ in the old lower space, without constants.
Since $\deg(uv-sw)\le a$ and the target degree is less than $a$,
the sum difference must vanish. Now $uv-sw=(u-s)(v-s)$.
One product replaces the last two. Fourteen products cannot be
dominant here. This conclusion allows unbounded weights.

**Product dimension, 6 histories.**
Without any rank restriction the output lies in $V_{13}^2$.
This space is spanned by $1,X$ and the 105 products of the 14
positive basis vectors in unordered pairs. To include $V_{13}$
itself, remove constants in each original product and apply
induction over the earlier gates. For each distinct sum of two
positive pivot degrees above $r$, one such product is independent
of the others modulo $\Pi_r$. If their number is $s$, the count
for an output of degree at most $r$ is at most
$$
                        156-e_{13}+107-s<r+1.
$$
The inequality is checked for each of these six prefixes.

## 4. Small rank on the last product space

All remaining targets have $r=201$. At a cut with $n$ positive
pivots, if all inputs of $j$ final products lie in the cut space,
their final contribution is a symmetric quadratic form of rank
at most $2j$ in the positive basis, plus an old readout.
A symmetric matrix on $n$ variables of rank at most $s\le n$
costs at most $f(n,s)=ns-s(s-1)/2$ parameters. This follows
by choosing a nonsingular principal block at the actual rank
and taking the Schur complement.

**Three parallel products, 4 histories.** The final steps are
$(240,240;480),(240,240;320),(160,160;201)$ with cut maximum
240 after twelve gates. The first two new pivots exceed every
later input. All factors thus belong to $V_{12}$ even though 201
is below 240. The cost is at most
$132-e_{12}+14+f(13,6)=132-e_{12}+14+63<202$.

**Three high directions in arithmetic progression, 50 histories.**
The last two steps are $(160,160;320),(160,160;201)$.
In $V_{13}$ write the four highest pivots $x>y>z>w$.
Here $x=160$, $x+z=2y$ and $2z>\max(201,x+w)$.
The quadratic matrix $Q$ has size 14 and rank at most four.
Its leading three by three block $A$ costs at most one scalar.
Indeed compare successively the five rows
$$
                2x,\quad x+y,\quad x+z=2y,\quad y+z,\quad 2z .
$$
Only $A$ contributes there. The first two comparisons force
$A_{11}=A_{12}=0$, and then $2A_{13}+A_{22}=0$.
The remaining two comparisons determine $A_{23},A_{33}$ in
order. Their right sides depend linearly on the one remaining
scalar. Thus either $A=0$ or $A$ is invertible, since
$\det A=-A_{13}^2 A_{22}$.

If $A$ is invertible, the cross block costs 33 parameters and
the remaining Schur complement has rank at most one, giving a
total at most $1+33+11=45$. For $A=0$, let the rectangular
three by eleven cross block have rank $s$. Its cost is
$s(14-s)$ and $2s\le4$. By independent basis changes put it
in rank normal form. The first $s$ rows of the low symmetric
block cost $f(11,s)$ and the remaining principal block has
rank at most $4-2s$, by elimination of the paired directions.
The three totals for $s=0,1,2$ are $38,43,45$.
In all cases $156-e_{13}+15+45<202$. The proof does not require
distinct products at the repeated central weight.

## 5. A gap in degrees or a forced earlier coefficient

The remaining 505 histories have top four positive pivots just
before the last gate
$$
       (2A,C,A,B)=(288,192,144,96)
                      \quad\text{or}\quad (320,240,160,80),
$$
and end with $(A,A;201)$. In both cases $2B<201$ and $201-A$
is absent from the degree list. Use monic representatives at
the indicated pivots. They need not be retroactively reduced at
later pivots. Write $U$ for the space of directions through $B$
including constants, and $T$ for the direction of degree $A$.
The last inputs lie in $T+U$ after normalization.

**Missing pivot, 411 histories.** In one alternative the last
three gates all have input degrees $(A,A)$, with new pivots
$2A,C,201$ in that order. Their common leading product $T^2$
must cancel in the output, leaving $T L+P$ with $L\in U$ and
$\deg P\le2B$. In the other alternative the last two gates have
input degrees $(A,A)$ and new pivots $2A,201$, with $C$ already
available. For $A=144$, the extra readout of degree 192 has
degree at most $2B$. For $A=160$ the verifier checks that 240
was created at gate 13 from $(160,80)$, so its readout is
itself of the form $T L'+P'$ with $L'\in U,\deg P'\le2B$.
In every alternative the required degree forces
$\deg L=201-A$ after combining the readouts, a contradiction.

The last two families have **zero slack in (1)**. It suffices
to save one unit on a single gate relative to the actual prices
used in that inequality.

**Early forced coordinate, 43 histories.** The last four gates are
$$
  (96,96;192),\quad(96,96;144),\quad(192,96;288),\quad(144,144;201).
$$
Fix $V_{12}$. Denote its monic representatives at 192 and 96 by
$P,H$. All its lower directions have degree at most 48.
Let $T$ be the new reduced monic representative at 144 after
gate 13. Modulo degrees through 240 the last two products are
$PH$ and $T^2$. Indeed a shift of $P$ by degree at most 144
or of $H$ by degree at most 48 changes only rows through 240.
Any shifts of $T$ have degree at most 96. The readouts do not
affect the comparison either. To reach 201 we must have
$$
                          T^2=PH\bmod\Pi_{240} .
$$
Hence rows 144 through 97 of $T$ are fixed over $V_{12}$ by
successive monic square extraction.

Gate 13 has charge 2. Its price is thus 22, exactly the two
lists of eleven lower positive coordinates in the monic factors
$H+u,H+v$. In $(H+u)(H+v)-P$ the coefficient at 144 is nonzero
and independent of the coordinate on $X$ in $u$. Row 97 has
coefficient one on that coordinate, since the other lower
direction has degree at most 48. Removing the remaining old pivots
does not change row 97. Its prescribed value after normalization
therefore determines that coordinate from the other 21. This
improves the price, contradicting (1).

**Late forced coordinate, 51 histories.** Here the last gates are
$$
          (160,80;240),\quad(240,80;320),\quad(160,160;201).
$$
Fix $V_{13}$ and denote the directions at 240 and 160 by $P,T$.
Write $G$ for the monic constant-free factor of degree 80 at
gate 14. Above 240 the comparison is
$$
                         P G=T^2\bmod\Pi_{240}.
$$
Indeed shifts of $P$ have degree at most 160, and shifts of a
last input have degree at most 80. Monic division determines
$G$ through degree one. Gate 14 has charge 2 again, so its
price $26-2=24$ counts both full lists of lower positive
coefficients. At least one such coordinate on $G$ is now
forced. This contradicts (1).

These arguments bound dimensions or rule out the degree itself at
every genuine realization. A finite union of proper algebraic
subsets remains nowhere dense in the real coefficient space.
Passing to real same-degree closure cannot recover an open set.
In particular no compactness assumption on the underlying weights
is needed.

## 6. Reproduction

Work in this directory. The C++ program includes the existing
transition code and is intended for an optimized 64-bit build.
The optional mode 15 turns off the extra order pruning in the
compressed suffix and uses a wider window. The order of the
printed records can vary. The Python check compares the entire
set of terminal choices, ignoring the cache statistics.

```sh
c++ -O2 -std=c++17 prefix_window.cpp -o prefix_window
./prefix_window 9 > run-15.txt
python -B terminal_fifteen.py run-15.txt
python -B delayed_forward.py
python -B delayed_crosscheck.py
```

The C++ line `REQUIRES TERMINAL TEST` means that the additional
Python and mathematical checks above are required. The
[stored terminal list](prefix-window-15.txt) can be tested with
`python -B terminal_fifteen.py` alone. The compact scan and
predecessor computations use different implementations of the
transition bounds, with shared mathematical premises.
[Replay](terminal-fifteen-replay.txt). This is not an end-to-end
Lean proof.

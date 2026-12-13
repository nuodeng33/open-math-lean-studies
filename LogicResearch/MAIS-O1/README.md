# MAIS-O1 — quantitative Löb overhead

The [problem](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O1.md)
asks for the joint growth of $F(k,n)$ up to constant factors in the
charged Enderton calculus. The [published v1](https://doi.org/10.5281/zenodo.25085227)
is the earlier staircase result. The later results below are research
notes and do not establish that full joint asymptotic.

* **[Current conditional upper bound](FRESH-RANK-MARKERS.md#7-assembly-and-scope).**
  Under the stated aligned PA assumptions and the external
  rectangular multiplication bound, the written charge is
  $F(k,n)=O((k+2)^{87/50}\log^{213/50}(k+4))$ uniformly
  in $n$. The simultaneous estimate combines the ranks
  of fresh labels with the two path reductions below.
  [Finite checks](verify_fresh_rank_markers.py) cover
  the selector and offset arithmetic. A matching lower
  comparison and the PA implementation remain open.
* [Shared first positions in dense prefixes](DENSE-PREFIX-POSITIONS.md)
  assign the turns of an endpoint path to blocks of consecutive
  rule slots. For maximum gap and fresh count $O(m^{.26})$
  this gives a static offset graph of $O(m^{1.70} L^2)$
  nodes. The [finite replay](verify_dense_prefix_positions.py)
  checks both kinds of offset recovery.
* [A second anchor for first discrepancies](SECOND-ANCHOR.md)
  lowers the one-row estimate to $O(m^{1.734} L^4)$ units.
  [Comparing boundary paths](HASHED-CONTRIBUTOR-PATHS.md)
  finds the winning contributing turn and its neighbor in
  $O(m^{5/3}L^4)$ units. Recovering all required offsets
  is a separate cost. See the
  [two-anchor replay](verify_second_anchor.py) and the
  [path comparison replay](verify_hashed_contributor_paths.py).
* **[Earlier conditional upper bound](GEOMETRIC-REPRESENTATIVES.md).**
  Under the stated aligned PA assumptions and the cited
  rectangular multiplication bound,
  $F(k,n)=O((k+2)^{7/4}\log^{17/4}(k+4))$ uniformly in $n$.
  A geometrically decreasing list of comparisons at each
  level shares first discrepancies, using one adaptive
  numerical pool across all levels. The simultaneous
  literal price now determines the logarithmic factor.
  [Finite checks](verify_geometric_representatives.py)
  test both origin types and chains of up to eight pointers.
  Neither a matching lower bound nor a compiled PA
  implementation is supplied.
* **[Why checker agreement must be specified](TEMPLATE-GUARD-SEPARATION.md).**
  The same raw checker can have an extensionally correct
  $\Delta_1$ representation agreeing provably on each fixed
  formula's entire numeral-substitution family and satisfying
  ordinary derivability, yet its reflection overhead can
  exceed a prescribed primitive-recursive rate at linear
  budgets. This changes the formula inside the box and
  can violate the standing expansion bound. It gives no
  such speedup for the intended natural predicate.
  [Finite checks](verify_template_guard.py) exercise the
  implication counts, countdown and append costs only.
* **[Long intervals of simultaneous failure](INTERVAL-ESTIMATE-FAILURE.md).**
  Every binary polynomial-time row-bounded estimate with
  sublinear row advice, even with a fixed computable correction,
  is beaten throughout exponentially many disjoint intervals
  $[2^j,2^{2^{\lfloor j/r\rfloor}}]$ per sufficiently large
  row. One near-equal-cost sentence witnesses each entire
  interval. The budgets and overheads can be taken arbitrarily
  far below saturation in the stated computable sense.
  [Finite checks](verify_clause_intervals.py) exercise Boolean
  gate clauses, input ranges and the exponent inequality.
* **[Near-equal proof lengths](NEAR-EQUAL-PROOF-COSTS.md).**
  The time obstruction persists even when each qualifying
  sentence must fit **both** proof budgets, exceed any
  computable length threshold in $n$ and have additive
  length gap at most $b(\rho)g(\rho)$, with $b$ the bit
  length bound and $g$ any unbounded nondecreasing computable
  positive integer function. No large reflection speedup
  is needed for this computational lower bound.
* **[Time to estimate the joint profile](BUDGET-TIME-LOWER.md).**
  Any uniform constant-factor estimate of $F(k,n)$ by a
  binary-output multitape algorithm takes $\Omega(k)$ time
  at every sufficiently late budget on each sufficiently
  large row, even with sublinear row advice. This is a lower
  bound on the cost of the estimate, not on $F/k$. It uses
  [linear written cost for an accepting run](LINEAR-RUN-INTERNALIZATION.md)
  and external soundness of concrete PA for run sentences.
  [The dyadic proof](DYADIC-ADVICE-LOWER.md) uses consistency
  and Löb alone, and gives sharp linear advice order for
  polynomial-time row-bounded majorization of $R$.
  [Finite checks](verify_linear_run_chunks.py) test the
  open-tail stack substitutions and clock arithmetic.

* **[Earlier conditional upper bound](REPRESENTATIVE-DESCENTS.md#3-one-arbitrary-pair).**
  Under the stated aligned PA assumptions,
  $F(k,n)=O((k+2)^{179/100}\log^{121/100}(k+4))$ uniformly
  in $n$. Two rounds of shared first differences combine
  with the [neighbor pattern at a dense fork](TRIE-FORK-OFFSETS.md).
  The simultaneous literal price is now $O(m^{7/4}L^5)$
  units. The one-row arithmetic comparison dominates.
  Neither the matching lower bound nor compilation of
  the underlying PA templates is supplied here.
* **[Earlier conditional upper bound](PACKED-EXIT-MARKERS.md#5-conditional-written-bound).**
  Under the stated aligned PA assumptions,
  $F(k,n)=O((k+2)^{9/5}\log^{21/5}(k+4))$ uniformly in $n$.
  All exit fields share one path address, and sparse contributing
  pieces share one marker per job and stride. Their actual
  clipped prefixes are essential. The same estimate applies
  at the reflection cutoff. The matching lower comparison
  and the PA implementation remain open.
* [A first-hit locator from sampled cut suffixes](CUT-SUFFIX-LOCATOR.md)
  costs $O(m^{7/4}L^4)$ literal units for arbitrary static
  right endpoints, with signed graphs for starts and cuts.
  It gives the winning fork and payload. Supplying positions
  for joint aligned comparisons remains a separate charge.
* **[Pooled path-count checks](POOLED-PATH-CHECKS.md).**
  Combining the digit products for all calls and adapting
  the comparison bands to the rule counts gives a one-row
  bound of $O(m^{9/5}L^2)$ units. This includes adaptive
  restarts and uses the stated arithmetic assumptions.
* **[Conditional bound using rectangular products](RECTANGULAR-DIGIT-PRODUCTS.md).**
  Under the stated aligned PA assumptions, the written bound
  is $F(k,n)=O((k+2)^{11/6}\log^{25/6}(k+4))$ uniformly in $n$.
  The path verifier uses $O(m^{33/20})$ gates. This still
  leaves a gap above the reflection-spectrum lower bound
  and does not implement the arithmetic templates in a checker.
* **[Padded blocks on sparse contributor lists](SPARSE-FORK-BLOCKS.md).**
  The simultaneous signed suffix evaluator now costs
  $O(m^{11/6}\log^5(m+2))$ units. Sparse gaps are handled
  separately at two scales. Whole padding blocks are reused
  across lists in different orders.
* **[Separate groups for fork and offset](TWO-GROUP-FORKS.md).**
  The earlier unrestricted joint literal charge was
  $O(m^{13/7}\log^5(m+2))$ units. With the spectral one-row
  bound and the stated aligned PA implementation hypotheses,
  $F(k,n)=O((k+2)^{13/7}\log^{29/7}(k+4))$ uniformly in $n$.
  A larger group finds the winner with a shared digit marker.
  A smaller one carries the offsets. The joint lower bound
  remains separated, and the PA templates are uncompiled.
* [Charging the two boundary leaves](BOUNDARY-LEAF-CHARGE.md)
  reduces the signed sampled-table construction to
  $O(m^{5/3}\log^3(m+2))$ nodes. Internal copies use ordinary
  sums and the exact searches share their running sums.
* [Singular-vector corrections for path counts](SPECTRAL-PATH-COUNTS.md)
  give a total verifier with $O(m^{17/10})$ Boolean gates.
  The witnesses and checks use finite integers. The PA cost
  argument uses the specified all-tautologies calculus. The
  resulting one-row price is $O(m^{37/20}\log^2(m+2))$
  units before charging identifiers.
* [Transferring the reflection budget across quotation schemes](QUOTATION-TRANSFER.md)
  needs only the PA implication from auxiliary to target
  provability on a certified pair of codes. For functional
  finite-state binary quotation, even with nondeterministic
  guesses, the extra charge is linear in the premise length.
  Thus the aligned upper bound below also transfers to
  these numberings, with the same $n$. This does not cover
  direct non-power-of-two positional formula codes.
* [Exact sampled tables with arbitrary signed cuts](SIGNED-STRIDED-LOOKUP.md)
  remove the nonnegative length assumption for path sums
  and sampled letters. Coarse coordinates stop at a narrow
  interval, where a balanced exact search suffices. The
  common dictionary and stride use $O(m^{7/4}\log^3(m+2))$
  additional grammar and addition nodes even at unknown
  query positions.
* **[Power saving for unrestricted signed suffix jobs](SIGNED-SUFFIX-BOUND.md).**
  With all internal cuts and arbitrary flips, the literal
  evaluator costs $O(m^{19/10}L^5)$ units. Under the aligned
  quotation and PA implementation assumptions, this gives
  $F(k,n)=O((k+2)^{79/40}\log^{41/40}(k+4))$ uniformly in
  $n$, with no additional condition on the witness.
  The full PA templates have not been compiled and the
  joint lower comparison still has a different exponent.
* [Signed lengths via graph cuts and residues](CUT-RESIDUES.md)
  allow exponentially severe cancellation. If cutting
  $r$ arithmetic nodes leaves expansion counts at most
  $2^d$, all nonnegative outputs cost $O(m(r+d+\sqrt m))$
  additions. A fixed power saving on $r+d$ suffices for
  the two-clipped suffix comparison, including the extra
  layer-boundary differences.
* [Comparing two clipped masters by first exits](CLIPPED-EXIT-ORDER.md)
  handles both internal truncations and either direction of
  parity on aligned suffixes. Under the nonnegative
  layer-length condition it removes the ordinary-master
  restriction, with $O(m^{19/10}\log^5(m+2))$ literal
  units in the square-root and relative-slack case.
  General signed lengths remain a separate problem.
* [Composing clipped paths on arithmetic progressions](STRIDED-PATHS.md)
  removes the job path assumption for one clipped master
  under a nonnegative length-graph condition. Suffix
  comparisons and flips cost $O(m^{19/10}\log^4(m+2))$
  literal units at square-root layer size in the
  stated relative-slack case. The construction also
  returns individual letters and sums on clipped paths.
* [Ordinary paths with the same marked turns](SHADOW-PATHS.md)
  allow auxiliary nodes, alternative lengths and repeated
  representatives for clipped joins. Against ordinary
  first prefixes the price is $O((m^{35/18}+P)\log^4(m+2))$
  literal units, with $P$ the cost of the auxiliary starting
  positions. A small such representation in general is open.
* [Subset sums of right turns](RIGHT-TURN-TABLES.md)
  handle ordinary first prefixes against arbitrary internally
  clipped second intervals. With $P$ the joint signed
  addition cost of the specified binary path masks, the
  price is $O((m^{19/10}+P)\log^4(m+2))$ literal units.
  A general power saving on $P$ remains open.
* [Modular first-hit markers](MODULAR-HIT-MARKERS.md)
  remove the list charge for arbitrarily many second-side
  prefixes with arbitrary internal cuts against ordinary
  first intervals. All orders and flips cost
  $O(m^{9/5}\log^3(m+2))$ literal units, improving to
  $O(m^{3/2}\log^3(m+2))$ for first-side prefixes too.
  The extension prices second intervals by their total
  prefix decomposition and signed length graph.
* [Nonnegative padding](SLACK-ADDITIONS.md) realizes
  differences with relative slack $\delta$ by actual
  additions in $O((m+q+1)\log((m+2)/\delta))$ rules.
  This is useful when several tables must fit in a
  prescribed interval of an ordinary grammar.
* [Arbitrary intervals on ordinary masters](ORDINARY-INTERVAL-WINNERS.md)
  allow independently shifted starts and ends supplied by
  a joint signed addition graph. All orders and flips cost
  $O(m^{63/32}\log^3(m+2))$ literal proof units. This
  handles external clipping on both masters at once.
* [All ordinary suffix orientations](ORDINARY-SUFFIX-PARITY.md)
  give both decision bits with arbitrary flips and arbitrary
  unequal children in $O(m^{13/7}\log^3(m+2))$ literal units.
  This removes the previous restriction on dense forks and
  logarithmic edge span. It leaves unrestricted internal
  prefix clipping and the joint bound for $F$ open.
* [One free operation and a progression of codes](PROGRESSION-EDIT.md)
  gives a direct linear conversion from a single editable
  digit multiplication, or a linked set of digit-one
  successors, under the stated proof-file tests. It uses
  open proof lines and an arithmetic progression of theorem
  codes, without computing a specific large witness.
* [Links between multiplication signs](OPERATION-LINKS.md)
  permit a direct linear proof even for some substitutions
  that create the whole numeral. Two separately editable
  digit operations within a fixed leading range suffice
  under the stated link and compression tests.
* [Direct quotation editing](QUOTATION-EDIT.md) gives a
  linear conversion test on the actual proof file. A graph
  on bounded local indices records which occurrences of
  the quoted term must change together. On the class
  with a successful near-shortest file the joint answer
  is comparable to its reflection spectrum cutoff.
  Substitutions forming the quotation can obstruct the test.
* [Repeated copies with unrelated inserts](REPEATED-INSERT-PARITY.md)
  cover ordinary suffix jobs when each longer second word
  is built from two equal copies with short inserts.
  With bounded insert lengths the cost is
  $O(m^{9/5}\log^3(m+2))$ literal units even for dense
  winning candidates and quadratic edge span.
* [A length threshold on the second grammar alone](FRONTIER-PARITY.md)
  gives all ordinary suffix answers with arbitrary flips at
  $O(m^{9/5}L^3+m^{4/3}H^{1/3})$ literal units, where
  $L=\lceil\log_2(m+2)\rceil$ and $H$ is $m$ plus the
  sum of logarithmic edge spans only for longer second
  roots. No occurrence ranks are required. A quadratic
  span sum remains possible.
* [Cross-stream parity by reversed anchors](REVERSED-ANCHOR-PARITY.md)
  handles $Q$ candidate right siblings in an additional
  $O(m\sqrt{Q+1}+Q)$ literal units without any occurrence
  rank, edge span or height condition. The retained sibling
  count can still be quadratic over all jobs.
* [First positions by deleting labels](FIRST-POSITION-SWEEP.md)
  give a joint $O(m\log(m+2))$ signed addition graph for
  all first occurrences in one arbitrarily clipped interval.
  For $r$ distinct second-side root and start pairs against
  ordinary first-side intervals, all decisions with flips
  cost $O((m^{9/5}+mr)\log^3(m+2))$ literal units, or
  $O((m^{3/2}+mr)\log^3(m+2))$ with first-side prefixes.
  The $mr$ term can still be quadratic.
* [End reserves for nested clips](END-RESERVES.md)
  compile any number of clips near an end into
  $O(m\log(mR+2))$ ordinary rules when each end
  parameter is at most $R$. Both sides may be cut at
  every join. This covers internal and final clips
  together for all flips under the endpoint condition.
* [Comparing ordinary winners](ORDINARY-WINNER-COMPARISON.md)
  gives all hit orders, including ties, on arbitrary
  ordinary suffix pairs in $O(m^{9/5}\log^3(m+2))$
  literal proof units. This includes both output bits
  for jobs without flips, and with flips when the first
  side is at least as long. Cross-stream parity in
  the opposite direction remains separate.
* [Addresses of sparse rule occurrences](ORDINAL-ORIGINS.md)
  handle arbitrary flips on two ordinary masters of
  linear total logarithmic edge span with jointly additive
  interval endpoints and the stated second-side occurrence
  ranks. With bounded ranks the cost is
  $O(m^{9/5}\log^3(m+2))$ literal units. A second-side
  prefix requires no such rank restriction.
* [Unequal splits and arbitrary shifts](NEAR-DYADIC-SHIFT-OBSTRUCTION.md)
  give $O(m^{9/5}\log^3(m+2))$ gates for bounded-ratio
  masters when the first side splits within polynomial
  additive error or the flip schedule has short period.
  At unpriced shifts only logarithmically many larger
  discrepancies can already force
  $\Omega(m^2/\log^2(m+2))$ gates. The obstruction
  does not apply to the joint addition model.
* [Selected groups on ordinary grammar paths](ORDINARY-PATH-GROUPS.md)
  use $O(m^{5/3}\log^3(m+2))$ literal proof units for
  one dynamic path group per request. This gives
  $O(m^{9/5}\log^3(m+2))$ units for one-sided interval
  winners with arbitrary length ratios and jointly
  additive positions. General merging and internal
  prefix cuts still need separate arguments.
* [Arbitrary intervals of dyadic words](DYADIC-INTERVAL-PAIRS.md)
  give ordinary circuits of $O(m^{3/2}\log(m+2))$
  gates with arbitrary shifts, lengths and flips.
  For unpriced interval endpoints the exponent is sharp
  up to logarithms by a matching counting family.
  This assumes equal-halves joins in the master words.
* [Dynamic access to compressed words with additive shifts](DYNAMIC-SHIFTED-TABLES.md)
  permits both row and column to be chosen independently
  at every request, with arbitrary collisions. Cost is
  $O(m^{3/2}\log^3(m+2))$ literal proof units. This
  includes querying arbitrary bits of arbitrary jointly
  additive integers.
* [Independent digit selection by shifted reads](SHIFTED-LITERAL-DIGITS.md)
  costs $O(m^{3/2})$ literal proof units for jointly
  additive rows, **including a different input index
  per row**. The construction reuses the same input
  selectors at every scale and reads five values of
  one Thue–Morse table. This deals with the binary
  column family in the literal output model.
* [Literal formula outputs](LITERAL-PAIR-FORMULAS.md)
  bypass a joint Boolean circuit under the Enderton
  assumptions. Two ordinary grammar descriptions of
  equal-length words suffice, even when the paired
  word is much larger. The proof charge is linear in
  their joint rule count in addition to the one-row
  test, measured in units. Arbitrary clipping remains.
* [Reduction to two color probes](COLOR-PAIR-REDUCTION.md)
  replaces general activation masks by one selected
  color per side per job. A power saving of $\delta$
  for these probes, $0<\delta\le1/2$, would give a
  saving of $\delta/4$ up to logarithms for the full
  circuit. The marker encoding preserves joint cuts.
* [First winners in short windows](WINDOW-SUFFIX-PAIRS.md)
  give $O(m(1+\log_2 D)^2\log^3(m+2))$ gates for all
  output bits when the aligned lengths are at most $D$,
  even inside exponentially longer words. Arbitrary
  flips and many windows per job are allowed, with the
  more general bound in that note.
* [Binary columns in suffix jobs](BINARY-COLUMN-SUFFIXES.md)
  show a counting obstruction for unpriced cuts. With
  joint addition graphs, a common selected digit can
  instead be recovered in $O(m^{3/2})$ gates. Both
  syntax functions realize the binary construction.
* [Static interval unions](STATIC-INTERVAL-UNIONS.md)
  give $O(m^{5/3}\log(m+2))$ gates for $O(m)$ arbitrary
  interval hit flags. A fixed power saving for the
  aligned conversion follows whenever the total corrected
  run count has a power saving, without any condition on
  the starting paths. General first winners remain open.
* [Sparse events and repeated words](SPARSE-EVENT-DIFFERENCES.md)
  give $O(m^{7/4}\log^3(m+2))$ gates for bounded label
  recency and $O(m^2)$ retained events, even with
  exponentially long gaps. With constant flips the
  dictionary alternative also handles arbitrary repeats
  of $O(m^{1/2-\eta})$ words for fixed $\eta>0$.
  Neither restriction is known for all suffix pairs.
* [Independent suffix pairs](INDEPENDENT-SUFFIX-PAIRS.md)
  give one sufficient circuit problem for both remaining
  charges. Jobs use only root pairs and independent label
  bits, with two output bits per job. A single circuit on
  arbitrary candidate vectors suffices under the stated PA
  hypotheses. The unrestricted circuit size remains open.
* [Priority decisions by prefix unions](PREFIX-UNION-DECISIONS.md)
  bound both joint circuits by $O(m\sqrt{m+Q}\log(m+2))$
  gates, where $Q$ counts the prefix queries covering
  equal-output runs. This extends the aligned power
  saving to some dense families with linearly many names.
  A sufficient bound on $Q$ in general is open.
* [First differences by length bands](FIRST-DIFFERENCE-BANDS.md)
  handle **all** compressed name comparisons at
  $O(m^{79/40}\log^2(m+2))$ units. In the aligned
  conversion under the PA hypotheses, just the joint
  free-bit and Boolean-value circuits still have separate
  charges. This replaces the earlier name restriction,
  including for exponentially long names.
* [Conversion from three Boolean circuits](CIRCUIT-INTERFACE-CONVERSION.md)
  reduces the aligned conversion to name differences, free
  bits and joint Boolean evaluation with an additional
  $O(m^{79/40}\log^3(m+2))$ written symbols. Under the PA
  hypotheses and the aggregate conditions in §5 it gives
  $O(K^{79/40}\lambda^{41/40})$ for that restricted family,
  $K=k+2$, $\lambda=\log_2(K+2)$. A fixed power saving for
  the unrestricted spectrum remains open.
* [Sampled boundary paths](SAMPLED-BOUNDARY-PATHS.md)
  compute all whole-stream branches in $O(m^{3/2}\log(m+2))$
  Boolean gates. One arbitrary input interval with jointly
  additive cuts now has a total verifier and conditional PA
  proof costing $O(m^{79/40}\log^2(m+2))$ units.
* [Polynomial-size blocks for syntax](POLYNOMIAL-PATH-GUARDS.md)
  use sign-preserving local replacements and exact long sums
  to verify clipping, bracket summaries and contributing marks
  for a constant number of queries. The cost is
  $O(m^{79/40}\log(m+2))$ units on jointly additive fields.
  The same inventory handles implicit substitution anchors.
* [Subquadratic additive path counts](SUBQUADRATIC-PATH-COUNTS.md)
  give an $O(m^{39/20})$-unit total verifier with a unique
  answer for a bilinear path sum on two arbitrary input masks.
  This supplies a fixed power saving for **general** joint
  letter tests including arbitrary addition-grammar addresses.
  It does not yet price the entire proof conversion.
* [Carries bounded at equality](EQUALITY-ONLY-CARRIES.md)
  give linear-unit joint letter tests for sparse signed expansions
  of left lengths and gaps in two families of nonbinary places,
  including Fibonacci and certain long backward recurrences.
  The certificate only needs small carries at an actual equality.
* [Path circuits and address circuits](JOINT-LETTERS-BY-PATH-CIRCUITS.md)
  give two conditional proof bounds for arbitrary joint letter
  tests, including a linear-unit bound for dyadic grammars and
  addresses in fixed-dimensional integer progressions. This
  covers arbitrary arithmetic progressions. The explicit path,
  address and cut words can all have worst-case joint grammar
  cost even for the same linearly certified queries.
* [Indexed parity certificates](INDEXED-PARITY-CERTIFICATES.md)
  replace sparse routing by joint letter tests on binary words
  whose queried positions are given by an addition grammar for
  the gaps. Linear proofs of the tests are equivalent to linear
  arithmetic tautology checks for single supplied typed spines.
  The sharp examples below have such short proofs by simultaneous
  long division. The general letter test remains unresolved.
* [Sharp simultaneous cut costs](TIGHT-JOINT-CUT-OBSTRUCTION.md)
  show that explicitly supplying either side of every cut can
  require $\Theta(m^2/\log(m+2))$ joint binary grammar rules for
  $m$ cuts of an $m$-rule word. Even genuine Enderton tautologies
  can force this cost for sparse first-event marks. This rules out
  linear size for those witnesses. It leaves unrestricted arithmetic
  proofs and the lower bound for $F$ open.
* [Small residues and sampled ranks](SMALL-RESIDUES-AND-SAMPLED-RANKS.md)
  supply the sharper aligned candidate. For $K=k+2$,
  $\lambda=\log_2(K+2)$, $\ell_0(x)=x$ and
  $\ell_{j+1}(x)=\log_2(\ell_j(x)+2)$ the estimate is
  $O(K^2\ell_2(\lambda)^2\ell_3(\lambda)^2/\lambda^2)$
  uniformly in $n$. It uses the same PA assumptions. The
  sharper factors come from exact small-residue sums and
  promised ranks in the Boolean circuit.
* [Uniform compressed syntax](UNIFORM-COMPRESSED-SYNTAX.md)
  gives the preceding conditional upper bound for aligned
  fixed-width character coding, with no name restriction.
  For $K=k+2$ and $\lambda=\log_2(K+2)$ the bound is
  $O(K^2\log(\lambda+2)/\lambda^2)$ uniformly in $n$.
  It uses logarithmic groups of weighted sums certified by
  singleton digits and additivity. For nonaligned codes only
  the syntax cost is replaced. The PA template assumptions
  and missing joint lower estimate still matter.
* [Adjacent jumps and exact levels](ADJACENT-JUMPS-AND-EXACT-LEVELS.md)
  removes the finite-reflection assumption from the oscillation
  conclusion. It gives exponentially many single-budget jumps and
  exact floor-level solutions, simultaneous intersections and common
  rows with two-coordinate jumps. It does not resolve the separate
  cost of finite reflection.
* [The near-quadratic argument](NEAR-QUADRATIC-CONVERSION.md) gives
  the new substitution, branching and first-event proof costs under
  its explicit natural implementation assumptions. The separate
  [multiplier reuse argument](QUADRATIC-MULTIPLIER-REUSE.md)
  replaces §7.2 to remove the remaining extra exponent for nonaligned
  positional codes. The resulting **candidate** upper bound is
  $O((k+2)^2)$ uniformly in $n$. The PA templates and actual checker
  alignment remain proof-audit obligations. Independent AI checks of
  the symbolic argument and finite replays are not an end-to-end PA
  proof generator or Lean verification.
* [Shared exact-value selectors](SUBQUADRATIC-SELECTOR-CERTIFICATES.md)
  sharpen the syntax charge to $O(k^2/\log k)$ under the same
  assumptions. This suffices in the aligned case. For general
  positional codes, the further **conditional** candidate
  $O_\eta(k^2/(\log k)^{1/2-\eta})$, uniformly in $n$ for every
  fixed $0<\eta<1/2$, uses a recent external Boolean multiplication
  size bound. The earlier quadratic candidate does not require that
  additional preprint input.

* [The axiom-support certificate](AXIOM-SUPPORT-CONVERSION.md)
  gives a separate candidate linear conversion criterion in the
  aligned implementation. The sum of the expanded lengths of the
  distinct axiom instances can be minimized over all supports by
  a bounded test. This yields matching joint bounds on the restricted
  spectrum in §7. It does not show that every compressed reflection
  proof has a sufficiently small support.

* [Outer-atom projection](OUTER-ATOM-SUPPORT.md) removes the
  expanded cost of **all propositional axioms** from that support
  bound at arbitrary quantifier depth. It uses the expanded target
  and a minimum set of nonpropositional axioms. A second direct
  test on the raw proof gives linear conversion for any numeral
  radix whenever its collected premises propositionally force
  the target. Neither test is known to cover every witness.

## What the last available reflection length tells us

Let $\rho(P)=\ell(\Box P\to P)$ and define the reflection spectrum
cutoff
\[
 R(k,n)=\max\big(\{0\}\cup\{\rho(P): |P|\le n,\ \rho(P)\le k\}\big).
\]
This is computable by a bounded scan of raw files through $k$ only.
Record the first budget for each distinct literal reflection conclusion
and take the largest recorded budget. There is no search for a proof
of $P$ in this definition. In particular the cutoff may be far smaller
than $k$. The eligible sentences are unchanged on replacing $k$ by $R$.

**Lower comparison.** Uniformly for sufficiently large $k,n$ one has
$F(k,n)\ge cR(k,n)$ for a fixed $c>0$, without the candidate
upper bound. If $R>0$, choose a sentence at that reflection length.
By the [weakening calculation](ADJACENT-JUMPS-AND-EXACT-LEVELS.md),
either its direct proof length is at least $R$ or it is at least
$R-C(n+1+\lceil\log_2(R+2)\rceil)$. Thus for $R$ large and
$n\le R/(4C)$, $F\ge R/2$. For $n>R/(4C)$ use
[the counting lower bound](COMPRESSION-AND-CONSERVATIVE-SPEEDUP.md)
$F(k,n)\ge c_0\min(k,n)$ and $R\le k$. Indeed exponentially many
distinct short implication tautologies with binary data have
reflection proofs linear in their data length and cannot all have
shorter-than-a-fixed-fraction direct proofs over the finite alphabet.
This also absorbs bounded positive $R$ and the case $R=0$ is immediate.

Thus under the quadratic candidate,
\[
 cR(k,n)\le F(k,n)\le C'(R(k,n)+2)^2.
\]
In particular $\log(2+F)=\Theta(\log(2+R))$ then holds jointly.
A universal linear unbounded-reflection conversion would give the
stronger $F=\Theta(R)$ at the original inputs, with no rescaling of
either budget and no smoothness assumption between jumps. Conversely
a uniform upper bound $F\le C(R+1)$ in the joint large-input region
would imply a linear conversion: apply it to any sentence with
$k=\rho(P)$ and $n$ at least both its length and the sentence cutoff.
Finitely many bounded reflection budgets are absorbed into the
constant by Löb's theorem. This is a reduction, not a proof of
linear conversion or a claim that no other asymptotic is possible.

## A comparison for unrestricted compressed files

The [valuation-family argument](VALUATION-FAMILIES.md) gives the
comparison $F=\Theta(R+J)$ at the original inputs, where $J$ is
the largest minimum price of a string dictionary excluding all
the specified families of Boolean valuations for a qualifying
target. This reduction uses the literal proof rules directly,
including arbitrary compression. A dictionary with $m$ nodes
needs at most $m+1$ simultaneous countervaluations and linear
order can be necessary. The unresolved issue is how large $J$
can be relative to $R$ in the worst case.

## A restricted test equivalent to linear conversion

In [the aligned implementation](AXIOM-NOTICING-CRITERION.md),
a uniform linear conversion is equivalent to short proofs of
unbounded provability just for two kinds of short-grammar inputs.
These are universal closures of conjunctions of ordinary axiom
instances, and closed tautologies of the form $P\to P$ with no
extra prefix. The equivalence retains the original proof calculus
and requires the stated syntax and PA template hypotheses. It
does not establish the linear cost of these tests or extend the
quotation construction to unrelated numeral radices.

[Implicit witnesses in instantiation](IMPLICIT-INSTANTIATION-WITNESSES.md)
give linear joint charges for true additive comparisons, prefix
or suffix tests with a shared remainder, and Dyck-depth extrema,
assuming the checker accepts the instantiated formula without
a separate paid field for the witness. The note records how
the cost changes if the checker requires that field.

[Typed stack actions](PERIODIC-STACK-FORMATION.md) give two
sufficient compressed-size tests for joint formula formation.
One uses signed lengths of periodic segments and the other
a shared word grammar for all input and output stacks. With
the listed binding certificates these give linear charges in
their description size for the empty-prefix noticing test.
The worst-case description size and general axiomhood remain open.

## Boolean intervals of the compressed proof

[Monotone rank maps](RANK-MAP-DECISIONS.md) and the
[interval routing argument](INTERVAL-RANK-ROUTING.md) give
$O(m^2\log\log(m+4)/\log(m+2))$ gates for paired first events
on arbitrary intervals in the two prefix-truncated streams.
The second proof removes the first note's supplied-root restriction.
Under the same PA assumptions, this module costs
$O(m^2\sqrt{\log(m+2)})$ symbols including its correctness tests.
The global cost also includes parsing, substitution and the
remaining arithmetic checks.

[Blocked binder certificates](BLOCKED-BINDER-CERTIFICATES.md)
extend this saving to the whole **aligned** conversion for
reflection proofs with few queried names. With $d$ the number
of variable-name classes specified there, the conditional price
is $O((d+1)(k+2)^2/(\log(k+4))^{3/2})$. This improves the
previous candidate for bounded $d$ and does not give an
unrestricted improvement when $d$ grows too fast.

[Competing events](COMPETING-FREE-EVENTS.md) remove the
name restriction for **whole-subtree freeness**, sentencehood
and ordinary absence tests. For substitutions whose replacement
omits the variable being replaced, only a dynamic additive
count remains beyond the name-independent checks. Substitution
by a term such as $Sx$ for $x$ needs separate treatment.

[Dynamic additive counts](DYNAMIC-ADDITIVE-COUNTS.md) solve
the arbitrary-name **count** query used by substitution. The
circuit and the conditional PA-unit charge are both
$O(m^2\log\log(m+4)/\log(m+2))$. Exact integer pivoting
bounds the joint precision of a low-rank approximation.
A small power-of-two residue of the actual recurrence restores
the exact integer result.

[A dynamic interval hit](DYNAMIC-INTERVAL-HIT.md) extends the
free-bit query to an arbitrary subtree and arbitrary name with
one set of universal tests. [Subtree length propagation](SUBTREE-LENGTH-PROPAGATION.md)
then handles self-containing terms and all ordinary substitutions,
including the edge from a relation to each maximal term.

## Reproduction and publication status

Run `python -B verify_sampled_paths.py`,
`python -B verify_polynomial_path_guards.py`,
`python -B verify_subquadratic_paths.py`,
`python -B verify_equality_carries.py`,
`python -B verify_path_letters.py`,
`python -B verify_indexed_parity.py`,
`python -B verify_joint_cut_obstruction.py`,
`python -B verify_small_residues.py`, `python -B verify_uniform_syntax.py`, `python -B verify_dynamic_interval_hit.py`,
`python -B verify_subtree_length_propagation.py`,
`python -B verify_dynamic_additive_counts.py`, `python -B verify_free_events.py`, `python -B verify_blocked_binders.py`, `python -B verify_interval_rank_routing.py`,
`python -B verify_rank_map_decisions.py`, `python -B verify_periodic_stack.py`,
`python -B verify_implicit_instantiation.py`,
`python -B verify_axiom_noticing.py`,
`python -B verify_valuation_families.py`,
`python -B verify_outer_support.py`, `python -B verify_axiom_support.py`,
`python -B verify_near_quadratic.py`,
`python -B verify_multiplier_reuse.py`, and
`python -B verify_o1_selectors.py` from this directory.
The checks cover finite join, binder and stream recurrences,
finite product circuits, literal specialization and modular examples.
Their limits are stated in the corresponding notes. No numerical
experiment can certify the diagonal or asymptotic claims.

The shared function and proof-length measure link the spectrum
and conversion arguments directly. Keep both on the O1 research
line, with the hypotheses and verification scope separated. The
published version and original issue are unchanged while work on
the full question continues.

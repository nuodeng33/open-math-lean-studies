# O8 — counting weak itineraries in a scalar return map

This note gives a sufficient null-basin test for the original
one-live logistic update. It is designed for a multiple tie on a
fixed hidden ray when two possible pair words remain. Time is
discrete and the step is fixed when proving each null statement.
The limiting scalar map below is used to count short words, not to
replace the trajectory at unbounded times.

The [two-cycle argument](WEAK-RETURNS-AND-CURVATURE.md) sharpens (2)
to the bound $\beta$ for every parameter, including double returns.
Thus the arithmetic test in §2 is optional.

## 1. A weak scalar word bound

Fix $0<q<1$, constants $a_0>a_1$ and $c>0$. Put $\beta=q^{-2}$.
Start at any point of a fixed bounded interval. At each step write
the symbol $j=0$ at negative $x$, $j=1$ at positive $x$, and allow
either at zero. Set
\[
                  x'=\beta(x+a_j-qc).                       \tag{1}
\]
Let $N_n$ count the possible length-$n$ words. No bounds on later
positions are needed here.

For words with all $n$ signs strict, each word occurs on an interval,
and the map to the final position has slope $\beta^n$. Let $L_n$
count such words. Fix $k$ with $\beta^k>2$. The cut points for
$k$ further steps belong to a finite set: pull zero back along
every formal word of length less than $k$. Distinct cut points
have some positive spacing $\delta$ (take one if there are fewer
than two). An interval of length $t$ gives at most $2+t/\delta$
strict continuations of length $k$. The total length of the
images of the strict cylinders at time $n$ is at most the initial
interval length times $\beta^n$. Thus
$L_{n+k}\le2L_n+C\beta^n$ and $L_n=O(\beta^n)$.

Starting at zero there are only two possible first choices. Each
continues deterministically until the first return to zero, if it
returns at all. With at most one returning choice, the number of
length-$n$ continuations from zero is at most $2(n+1)$: one can
repeat the returning excursion until a final choice. With two
returning choices and minimum return length $l$, the number is
at most $2^{1+\lfloor n/l\rfloor}$ by counting decisions.
A word hitting zero for the first time at step $j$ has a strict
prefix and starts its remaining word at zero. Summing these bounds
over first hits gives
\[
 \limsup_{n\to\infty} N_n^{1/n}
 \le \max(\beta,\mu),\qquad
 \mu=\begin{cases}
 1&\text{at most one returning choice},\\
 2^{1/l}&\text{both choices return}.
 \end{cases}                                               \tag{2}
\]
The argument includes simultaneous cut points. Treating a zero
as having just one continuation without justification would miss
some limiting words.

## 2. An arithmetic obstruction to rapid double returns

A word $w$ returning to zero from zero in $l$ steps satisfies
\[
          P_w(q)=\sum_{j=0}^{l-1}(a_{w_j}-qc)q^{2j}=0.      \tag{3}
\]
If both first choices return, concatenate their returning words
in the two different orders. The resulting words start with
different bits, have equal length and both return. Subtract (3)
for the two words and divide by $a_0-a_1$. The resulting nonzero
integer polynomial has constant coefficient $\pm1$ and leading
coefficient $\pm1$, since the coefficients of its even powers
are in $\{-1,0,1\}$ and all odd powers cancel. Hence $q$ is an
algebraic unit: its irreducible primitive polynomial has leading
and constant coefficients of absolute value one.

Consequently for rational $a_0,a_1,c$ and any closed interval
$I=[q_0,q_1]\subset(0,1)$ one can certify the strict bound
\[
                   \limsup N_n^{1/n}<q^{-4}                \tag{4}
\]
throughout $I$ by a finite test. Check that no feasible weak
zero-return word of length $l$ with $2q_1^{4l}\ge1$ has a root
of (3) in $I$ which is an algebraic unit. If both branches
return their shorter word must then have $2q^{4l}<1$.
Equation (2) proves (4). One may test any superset of feasible
return words, and subdivide $I$ for the tests. This criterion
is sufficient only.

## 3. Transfer to the actual logistic pairs

Suppose the limiting hidden parameters under study belong to
one fixed ray in $\mathbb R^3$. On the trajectory class in
question assume the following tail conditions.

* We have convergence to zero readout and a point of the ray,
  with eventual strict alternation of the scalar sign, and
  $q=Q_\infty-1$ in a compact subinterval of $(0,1)$. The two
  consecutive masks of each pair are specified by its bit $j$.
  Write $A_i$ for the successive absolute readouts, counting
  individual steps.
* As the allowed positive step $\eta$ tends to zero, the
  one-step ratios $A_{i+1}/A_i$ are within $o_{\eta\to0}(1)$
  of $q$ on a sufficiently late tail. The trace variable $x$
  stays in a common bounded interval on the tail, and at
  consecutive pair starts the symbol agrees with its sign and
  (1) holds with additive error $o_{\eta\to0}(1)$. Tail
  starting times may depend on the trajectory. The errors must
  admit bounds tending to zero uniformly over the class after
  these resets.
* For all sufficiently small steps the allowed $q$ lie within
  a shrinking neighborhood of a fixed compact set $K\subset(0,1)$
  on which (4) holds. The limiting analytic branch derivatives
  at each endpoint have absolute determinant at least $q$.

Then for every sufficiently small fixed step this class has zero
probability under an absolutely continuous initial law.

Indeed for each $q_*\in K$ take a finite block length $n$ with
$N_n q_*^{4n}<1$, using the common initial interval including
its endpoints. Choose $0<b<q_*<d<1$ with
$N_n d^{6n}<b^{2n}$. There is a neighborhood of $q_*$ and a
positive tolerance such that every length-$n$ perturbed word
starting in the interval belongs to the weak word list at $q_*$.
Otherwise a convergent subsequence of initial coordinates, a common
word and perturbations tending to zero would give the same word
with weak signs under (1) at $q_*$. This is why (2) counts both
letters at a zero. Shrink the neighborhood to ensure $q>b$ and
late ratios at most $d$. A finite subcover of $K$ implements all
these conditions at once, including for parameters sufficiently
close to $K$.

For each such block choice and fixed step, localize near the
limiting point to a bounded open ball on which each analytic mask
extension is injective with absolute Jacobian determinant greater
than $b$. This follows from the inverse function theorem at the
limit. In the logistic model the determinant magnitude there is
$q+\eta^2\|h_M\|^2$ by the block matrix in
[the period-two proof](PERIOD-TWO-EXCLUSION.md).
Use countably many such balls and tail start times with the chosen
pair parity, ratio bound and word restriction. After $2nk$ steps
the absolute readout is $O(d^{2nk})$. The hidden distance to the
limiting line is $O(d^{2nk})$ by summing the future displacements
$\|\Delta u\|\le\eta(2L+1)|a|$. The constants are uniform on this
localization. Thus the terminal volume is $O(d^{6nk})$ from the
readout and two coordinates perpendicular to the line. The remaining
coordinate is bounded. Each prescribed word has inverse volume cost
at most $b^{-2nk}$ by injectivity on its domain. There are at most
$N_n^k$ words by cutting into blocks. The total bound tends to zero.
Use finite-time absolute continuity and the countable union to
finish the proof. This argument needs no invariant distribution
for the scalar recurrence and no asymptotic interchange of the
training-time and step-size limits.

# Finite adaptive choices on a cycle of gap comparisons

Use the monic open gaps $H_a$ and their relative closures $B_a$ in degrees $a=32,44,56$ as in [GAP-CYCLES](GAP-CYCLES.md). Write binomial descending coordinates
$$
 x_j=[X^{a-j}]\,P/\binom aj,\quad x_0=1,\qquad
 (T_b x)_j=\sum_{k=0}^j\binom jk b^{j-k}x_k,\qquad
 (\delta_s x)_j=s^j x_j .
$$
A monic affine map is extended linearly using the zeroth coordinate. A pool is a finite list of fixed such maps, from one degree to another.

**Theorem.** Make a finite cycle starting at 32 and passing through 44 or 56. At each step suppose every monic point of the sending closed gap is taken into the next closed gap by *some* member of that step's pool. The choice may vary arbitrarily with the input. Suppose the maps have normalized first rows
$$
        y_1=x_1,\qquad y_2=x_2+h,\qquad y_3=x_3+3h x_1,              \tag{1}
$$
where even the constant $h$ may vary through a pool. No other rows are restricted. Then all gaps on the cycle are empty. In particular, the number of available maps may be arbitrarily large as long as it is finite. We use the proved simultaneous profiles in [PAIRED-ODD](PAIRED-ODD.md).

The hypothesis on closed gaps follows from the analogous assertion for any dense subset of each open gap, with membership even only in the next closed gap. This uses finiteness and continuity. If all maps in each pool have common first three rows of triangular form with nonzero diagonal and the comparisons take open gaps into open gaps, one may use the signed-dilation normalization in [GAP-CYCLES §1](GAP-CYCLES.md) to obtain (1). Indeed any input killing the common third centered entry works against all maps simultaneously. A fixed common output affine change does not change the comparison. The same works for closed-gap comparisons if each map has rank at least four on the first five descending outputs in monic coordinates. In this last case, in the notation of [GAP-CYCLES §1](GAP-CYCLES.md), there is at least one nonzero direction $(a_i,b_i)$ on rows four and five from changing the input while keeping the first three entries fixed. Choose the common center $u$ of the crossing to avoid $b_i-5u a_i=0$ for all such directions. The cubic argument allows an open set of $u$ whenever normalization fails. A common arbitrarily small perturbation inside the open gap then makes the centered fifth entry nonzero for all maps. We do not infer (1) from an arbitrary collection of different triangular heads.

## 1. Required real angular inputs at 32

For a vector $v$ indexed by the odd drops $5,7,\ldots,29$ call it covered if **no** centered monic sequence in $B_{32}$ with $x_3\ne0$ satisfies
$$
 x_3\to0,\qquad x_j\to0\ (j=2,4,\ldots,26),\qquad
                x_j/x_3\to v_j\ (j=5,7,\ldots,29).                \tag{2}
$$
For example a regular genuine first-variation inverse at $x_3=1$, these odd values and zero other active entries suffices, by the rescaling in [GAP-RIGIDITY §§1,6](GAP-RIGIDITY.md). Use only the following inputs.

* For each odd $5\le j\le29$, both $e_j$ and $-e_j$ are covered.
* For each pair
$$
                (5,9),\quad(7,15),\quad(9,21),\quad(11,27)           \tag{3}
$$
and each sign $\sigma$, the profiles
$$
              \sigma(e_{j_2}+\rho e_{j_0})
$$
are covered for $\rho$ in an open dense subset of $\mathbb R\setminus\{0\}$. The pair in (3) is ordered as $(j_2,j_0)$.

Here $e_j$ indexes a **drop**, not a monomial degree. Positive dilation multiplies the $j$th ratio by $s^{j-3}$, so a single magnitude in the first condition suffices for each sign. For regular first-variation solutions the sign change at imaginary input scale, implemented by real coefficient signs in [SIGNED-SCALES](SIGNED-SCALES.md), reverses both coordinates in (3) if $j_2\equiv1\bmod4$, since in this case also $j_0\equiv1\bmod4$. It need not do so when both indices are 3 modulo four. The simultaneous direction theorem [PAIRED-ODD](PAIRED-ODD.md) gives **all real values** of the nonzero ratio, along with both signs at each individual odd drop. The diagonal conversion to binomial units just rescales the two coordinates by positive constants. We do not require a choice of continuous inverse for these profiles.

## 2. Composition and removal of unbounded free entries

Assume that a gap is nonempty. Then all closed gaps on the cycle are nonempty, hence so are the open ones. Choose a stop at any degree $n>32$. Let $\mathcal A$ be all compositions up to that stop and $\mathcal D$ all compositions on the return to 32. Each list is finite. The choices may be made afresh at each step, including after any free affine change of the current input.

For $s>0$ consider the finite list of endomorphisms
$$
           C_{A,D}(s)=\delta_{1/s}^{32}D\,\delta_s^n A ,
                  \qquad A\in\mathcal A,\ D\in\mathcal D .         \tag{4}
$$
They still have first rows of type (1), because the shifts in row two add under composition and are multiplied by $s^2$ under dilation conjugation. No *individual* map on this list need preserve the gap.

For each $A$ the condition
$$
                  A((X+b)^4)\in \Pi_2+\mathbb R(X+b)^4             \tag{5}
$$
is polynomial in $b$, by centering the variation at $b$. Unless it holds identically it holds at only finitely many $b$. Write $\mathcal A_0$ for the sublist on which it holds identically. All members of $\mathcal A_0$ send $\Pi_4$ into $\Pi_4$, since the shifted quartics span $\Pi_4$.

For **any** $s>0$ and any center $b$ outside that finite exceptional set, each $p\in B_{32}$ of center $b$ admits some pair in (4) with $A\in\mathcal A_0$ and
$$
                            C_{A,D}(s)p\in B_{32}.                  \tag{6}
$$
Indeed all $p+\tau(X+b)^4$ belong to $B_{32}$ by the free readouts of the three dominant histories, using closure of the gap as in [GAP-RIGIDITY](GAP-RIGIDITY.md). Take $\tau\to+\infty$. For every trial choose a successful $A$, then apply the free dilation at the stop and choose a successful $D$ on the return. Pass to a subsequence with the same pair. The intermediate images under $A$ lie in $B_n$ with center $b$. If (5) fails, some centered active coordinate varies on this line. By [ALL-LINES](ALL-LINES.md) its tail is in a regular open image, impossible in $B_n$. Thus $A\in\mathcal A_0$. The final images after (4) lie in $B_{32}$ with center $b$ as well. The same tail argument at 32 forces $C_{A,D}(s)((X+b)^4)$ to be a free readout there. Subtracting that readout in $B_{32}$ proves (6). In particular we have **not** subtracted a quartic in $B_{56}$, where that operation is not available in general.

In ordinary monomial coordinates the cubic diagonal of (4) is a linear combination of $s^{n-4-29},\ldots,s^{n-29}$ whenever $A\in\mathcal A_0$. All exponents are positive, so one can fix a single $s>0$ for which this diagonal differs from one on the entire remaining finite list. It is the same diagonal in binomial coordinates. Discard the other maps and fix this $s$.

## 3. One common translation and one common lower input

For any remaining map $C$ put $C^{[b]}=T_{-b} C T_b$. Its first rows remain (1). For all but finitely many $b$, at least one of
$$
                C^{[b]}_{j0},\quad C^{[b]}_{j2}
                       \qquad(j=5,7,\ldots,29)                    \tag{7}
$$
is nonzero. Otherwise all these polynomials vanish identically. The same vanishing at rows one and three follows directly from (1). Write $P_j(b)=C^{[b]}_{j0}$. The identity of [GAP-RIGIDITY (6)](GAP-RIGIDITY.md) reads
$$
 C^{[b]}_{jk}
   =\sum_{v=0}^{\min(j,k)}
       \binom jv\frac{P_{j-v}^{(k-v)}(b)}{(k-v)!}.
$$
At odd $j\le29,k=2$, vanishing of the odd $P$'s gives constancy of all the even $P$'s through row 28. The same formula at $j=k=29,b=0$ gives $C_{29,29}=P_0=1$, contrary to §2.

Choose $b$ simultaneously avoiding all exceptional values of §§2–3. For every map $C$ let $j_0,j_2$ be the first nonzero odd rows in columns zero and two respectively of $C^{[b]}$, omitting absent columns. Put
$$
                  M_C=\max\{3/(j_0-3),\ 1/(j_2-3)\}.
$$
The two numbers can tie only when $j_0=3(j_2-2)$. Thus $j_2=\ell+2$, $j_0=3\ell$ for odd $\ell\ge3$ and $3\ell\le29$. This gives exactly (3). At a tie put $Z_C=C^{[b]}_{j_0,0}$ and $D_C=C^{[b]}_{j_2,2}$, both nonzero.

Choose a centered monic $y\in H_{32}$ with $\alpha=y_2\ne0$, $\beta=y_3\ne0$, requiring simultaneously for **all tied maps**
$$
                   \rho_C=\frac{Z_C\beta^2}{D_C^3\alpha^3}           \tag{8}
$$
to avoid the exceptional ratios of both signs in §1. This is possible. Centering identifies the full monic gap with the product of its centered slice and the real center line. Thus the centered gap contains a nonempty relatively open set where $\alpha,\beta$ may vary independently. For every tied map, (8) has nonzero derivative in $\beta$ there. The inverse image of each required open dense set is open dense in that region. Intersect only finitely many of them. There is no requirement that the same pair in (3) occur for different maps.

Apply (6) to $p=T_b\delta_t y$ for a sequence $t\downarrow0$. Select a fixed successful $C$ along a subsequence. The centered output $C^{[b]}\delta_t y$ lies in $B_{32}$. Its third entry is $t^3\beta$ and each other odd row is
$$
              C^{[b]}_{j0}+t^2\alpha C^{[b]}_{j2}+O(t^3).
$$
After the further positive dilation $d t^{M_C}$ for fixed $d>0$, all active even entries and the third entry tend to zero. If the maximum is unique, a single nonzero ratio remains in (2), whose magnitude can be normalized to one by choosing $d$. If the maximum is tied, the two surviving ratios are
$$
              d^{\ell-1}\alpha D_C/\beta,\qquad
              d^{3(\ell-1)} Z_C/\beta.
$$
Set $d=|\beta/(\alpha D_C)|^{1/(\ell-1)}$. The limiting vector is exactly $\sigma(e_{j_2}+\rho_C e_{j_0})$ where $\sigma=\operatorname{sgn}(\alpha D_C/\beta)$. Both cases contradict §1. This proves the theorem.

In contrast with a fixed operator preserving the gap, the choice on the finite list might switch after flipping the sign of $t$. This is why a one-sign exclusion by itself is insufficient in this argument.

## 4. One common input works against the whole finite list

Here is a positive statement **without** assuming any transportation
property. Given any two finite pools $\mathcal A,\mathcal D$
satisfying (1) on the trip from 32 to $n$ and back, fix any
centered monic $y$ of degree 32 with $y_2y_3\ne0$.
There are shared numbers $b\in\mathbb R$, $s,t>0$, and $v\in\mathbb R$
such that for
$$
               p=T_b(\delta_t y+v X^4)
$$
every pair $A,D$ in the pools satisfies
$$
     A p\in\operatorname{int} K_n
        \qquad\text{or}\qquad
     D\,\delta_s^n A p\in\operatorname{int} K_{32}.                 \tag{9}
$$
Here $K_a$ is the full closed attainable cone. In the second case
the interior is even in the union of the dominant closures.
No prior estimate on an error appears. The same $b,s$ can be used
for every eligible input, and $t$ can be arbitrarily small.

Indeed choose $s,b$ as in §§2–3. For each surviving $A\in\mathcal A_0$
and each $D$, the proof of §3, now applied to this specific $y$,
puts $C_{A,D}(s) T_b\delta_t y$ in the indicated interior for
all sufficiently small $t>0$. Use the full angular profiles, so
there is no exceptional ratio to avoid in (8). Take the minimum
of the finitely many positive thresholds. The centered directional
test uses only A, B or C at 32. If the extra variation
$C_{A,D}(s)((X+b)^4)$ lies in the free subspace, this interior
persists for **every** $v$, by the centered quartic shear on
the dominant closures. If the variation is active, the whole
tail is regular by ALL-LINES. For $A$ outside $\mathcal A_0$
the first image is regular for large $v$, independently of $D$.
Now take $v$ larger than all applicable thresholds. Undoing
the common final dilation preserves the stated interiors.
This proves (9). The qualifier on the dominant closures holds
for any second endpoint obtained by this proof.

Compared with [THREE-TRIPS](THREE-TRIPS.md), the four simultaneous
profiles reduce the bound from three trips to one, even against all
members of finite pools at once. The endpoint furnished by the
intermediate value argument may be only interior to a closure.
No nonvanishing condition at the crossing is taken for granted.

## 5. A quantitative consequence for adaptive comparisons

Write $e_a$ for distance to $K_a$ in the original coefficient norm.
For a pool $\mathcal A$ from 32 to $n$ and a fixed $L\ge0$ define
$$
 d(\mathcal A)=\max_{\|x\|=1}
     \big(e_{32}(x)-L\max_{A\in\mathcal A} e_n(Ax)\big)_+ .
$$
Use the analogous definition for $\mathcal D$ in the opposite
direction, and put $d_*=\max(d(\mathcal A),d(\mathcal D))$.
These are defects of comparison, distinct from the degree function.
We may choose the most favorable map separately at every target.
For fixed finite bounds on both list lengths, on their operator
norms and on $L$, there are **uniform** constants $C<\infty,\theta>0$
such that
$$
     d_*\le \max(\mathcal E_{32},\mathcal E_n)
                                \le C d_*^\theta .                 \tag{10}
$$
Here $\mathcal E_a$ is the full error. Neither constant is chosen
from the unknown ratio of errors. We assume the pools nonempty.
The constants do not have to be uniform as the lengths grow.

We give details since compactness of an individual list alone
would not give uniformity over the lists. Pad shorter lists by
repetitions. The set of eligible pairs of lists of matrices is
compact semialgebraic by (1) and the norm bounds. Use unit tests
of degree 32. Normalize a dense set of them to the $y$ above.
For each pair of lists, (9) provides a dense set of unit tests
with the following witnesses.

* An invertible linear map $T$ consisting of leading normalization,
  translation and dilation and a centered quartic shear. As in
  [THREE-TRIPS §4](THREE-TRIPS.md), the shear can be implemented
  by $I+v(4!/32!)\partial_X^{28}$ at the centered monic point.
  The whole operator preserves the union of the three dominant
  closures in both directions.
* A positive scale $s$, such that for each pair in the lists
  the test $z=Tx$ satisfies (9) with $p=z$.
* The vector $z$ is outside the finite union $U$ of nondominant
  closed images at 32. This can be required because $T$ can
  be held fixed in an open neighborhood of the original input.
  The endpoint conditions are open, and $T$ is invertible.
  Here (9) is tested by homogeneous extension at arbitrary nonzero
  leading coefficients. When holding $T$ fixed the neighboring
  vector $z$ need not be monic.
  For convenience include the origin in $U$.

One can take as the endpoint regions just the interiors of the
chosen dominant closures in the proof, or the open regions
obtained from the angular and ordinary tests. They are
semialgebraic. For $R\ge2$ require all four operator norms of
$T,T^{-1},\delta_s,\delta_{1/s}$ to be $<R$, and
$\operatorname{dist}(z,U)>1/R$. This gives increasing families
of test sets. Every admissible witness still works on an open
neighborhood of the pair of lists and of $x$, **with the same
matrices $T$ and $\delta_s$**. Thus for any fixed net precision
one can choose a common $R$ for the entire compact parameter
space. In detail at each parameter take finitely many witnesses
forming a net with strictly better precision, extend to a
neighborhood and use a finite subcover in parameter space.
As in THREE-TRIPS §4 the supremal distance to the respective
test set, now taking the supremum also over list pairs, is
semialgebraic and tends to zero. It is bounded by $C_0 R^{-1/a}$
for some positive integer $a$ and all sufficiently large $R$.

At a witnessed point, for each $A$ either $e_n(Az)=0$ or
$e_{32}(D\delta_s A z)=0$ for **all** $D$ in the other pool.
In the second case
$$
             e_n(Az)\le R\,d_*\,\|\delta_s A z\|.
$$
Using $\|z\|\le R$ therefore gives
$e_{32}(z)\le C_1 R^3 d_*$, with constants from the fixed bounds.
If this is below $1/R$ a nearest output belongs to a dominant
closure, and $e_{32}(x)\le C_1R^4 d_*$ by $T^{-1}$.
Otherwise the same inequality holds by the unit bound.
The Lipschitz estimate gives
$$
                 \mathcal E_{32}\le C_1R^4 d_*+C_0 R^{-1/a}.
$$
Optimize at $R=d_*^{-a/(4a+1)}$ when $d_*$ is small and positive,
and use a limit when it vanishes. Larger values need only the
unit bound. The estimate for $\mathcal E_n$ follows by applying
the comparison for $\mathcal D$ once. This proves (10) with
$\theta=1/(4a+1)$.

## 6. Logical scope

The zero-defect test for these finite lists is as strong as
proving both endpoint errors zero. This does not settle the
[local convexity problem](TYPICAL-COST.md), which asks only about
the existence of some positive error and allows unrelated positive
errors. For example the theorem permits both errors to be
positive, in which case no pair of lists with the specified
leading entries can accomplish the indicated task.

A further easy variant applies to pools triangular in **every**
row where the first three diagonal coefficients in binomial units
are $a,a^2,a^3$ for a nonzero $a$ that may depend on the member.
Conjugate all maps by $\delta_{1/t}$ on the destination and
$\delta_t$ on the source. As $t\to+\infty$ only their equal-index
entries survive, extending by zeros where no such input exists.
For a closed-gap implication at each fixed input one may pass to
a subsequence with one member selected. The limits give (1) after
the fixed output dilation $1/a$ on each separate member. Thus the
qualitative conclusion still holds. No uniform bound for such
a degeneration is included in (10).

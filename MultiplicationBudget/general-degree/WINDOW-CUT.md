# Loss windows, reordering and a first break in the second differences

In the real same-degree model, $d_{\rm alg}$ means the highest degree
whose real coefficient image contains a nonempty open set. The earlier
[algebraic table](SYNTHESIS.md) and
[degree 128](TWELVE-FORWARD.md) extend to
$$
             d_{\rm alg}(13)=150,\qquad d_{\rm alg}(14)=174 .
$$
In particular $150-2\cdot 128+108=2$. The hypothesis that after the
initial budgets the second differences always belong to $\{0,4\}$
already fails here. The next difference $174-2\cdot150+128$ is again 2.
Both differences are **positive**.
Nothing here proves or refutes convexity for arbitrary budgets,
or gives the real Euclidean boundary at these degrees.

The [lower computation](DELAYED-FRONT.md) takes the budget only,
chooses a profile by width costs and tests the actual differential.
Its first trials at 13 and 14 reach 150 and 174. In a different, trimmed square
chart the coefficient determinant is $-1\bmod257$.
The square determinant at 14 is $96\bmod257$.
The upper computation checks **all** degrees above that witness,
including high intermediates and cancellations.

## 1. Notation and a movable cut

Use [BELLMAN §§1–4](BELLMAN.md) for normalization, field points, edge
charges and the parallel suffix bound. Before a gate let the positive
pivots be $d_0>\cdots>d_{n-1}=1$, with $n-1$ gates already used.
An edge has factors of degrees $a=d_i\ge b=d_j$, raw degree
$S=a+b$, new pivot $z$ and charge $\ell$. The cost in scalar
parameters is at most $2(n-1)-\ell$. For a target of degree $r$
let $H$ be the number of pivots strictly above it at the end. With $m$
effective products and cumulative charge $e$ we need
$$
                         r+H+e\le m^2+1.                       \tag{1}
$$
We examine a shortest program at a generic target. The last new
pivot is at most $r$. Shorter programs must be excluded separately.
For 13 and 14 even the raw bounds $12^2+1=145$ and $13^2+1=170$
respectively suffice.

**Adjacent exchange.** We can assume throughout that
$$
                             z_i\le S_{i+1}.                    \tag{2}
$$
If the reverse strict inequality holds, both factors of the next
product belong to the space before gate $i$. Indeed adjoining a
direction of pivot $z_i$ leaves unchanged the part of smaller degree.
Execute the next product first. Its new pivot is the same since
its entire degree is smaller than $z_i$. The original product can
still be executed and its new pivot is unchanged by the new lower
direction. The space after both gates is unchanged. Swapping decreases
the number of inversions in the new-pivot list, so the process terminates.
Compute charges in the resulting order. There is no assertion that
individual charges stay fixed. This argument works over the reals
as well as at a generic field point.

## 2. A window of the remaining loss

Write $h(v)=\#\{d_i>v\}$. At any edge
$$
                    \ell\ge i+j,\qquad \ell\ge h(z-a).            \tag{3}
$$
For the second claim count the old positive pivots $v\le b$
with $a+v>z$. If $a+v$ is missing, $v<b$ and the coefficient
of the second factor is forced by that row. These are among the
forced rows charged by BELLMAN. If $a+v$ is present, charge the
distinct pivot $a+v>a$ against the $i$ positions. The $j$ positions
above $b$ account for the rest. This is the counting mechanism of
[ENERGY §1](ENERGY.md), here applied to the normalized costs.

Fix any lower threshold $L$ and a prefix charged $e$. Let
$B=m^2+1-L-e$. If $0\le B<n$, every subsequent admissible step
starts in the retained window of $B+1$ highest pivots. In detail,
$$
     0\le i\le j,\quad i+j\le B,\qquad z\ge a+d_B>d_B .         \tag{4}
$$
After inserting $z$ and subtracting any valid lower charge $q\le\ell$,
the new window of size $B-q+1$ is determined from this window.
Repetition of the raw degree and all old rows above $z$ are visible.
All counts of forced rows with $a+v>z$ or $b+v>z$ use only visible
pivots. For the direct recording price the total count $n$ gives
the number below $z$ by subtraction. At the final step $r\ge z$
ensures that the target pivot and every pivot above it are visible.

Thus the following **necessary** suffix test is exactly computable on
these small windows. Try the pairs in (4), use $z=S$ for a fresh sum
and every missing $a+d_B\le z<S$ on a repeat. Use
$$
 q=\max\{i+j+|C|,\ 3n-1-z-h(z)\}
$$
with $C$ the union of forced rows in BELLMAN §1. Recurse with $B-q$.
At the last step a candidate must satisfy (1) using the discounted
charges. It suffices to try $z$ when $z\ge L$ and the least old
pivot $\ge\max(z,L)$, since $r+h(r)$ is nondecreasing in the integer
$r$. This projection preserves every true continuation. It can
retain spurious ones. The full calculation still applies the other
BELLMAN prices to each actual edge. In particular no choice of a
window certifies a real lift.

### A high-pivot lower bound

At a prefix with $t=m+1-n$ steps left suppose $h>0$ visible pivots
are above $L+B$. They are high for every target in the test. Then
$$
 B\ge\min\{3h+(t-1)\min(3,2h,n),\ m+\max(2,h+t-1)\}.             \tag{5}
$$
To see this, use the actual target and count all later high pivots.
If both final factors have degree at most $r$, their charge and the
readout together cost at least three per high pivot. Each intervening
step either adds such a pivot or adds a low one. A low step pays at
least $2h$ on low inputs, or at least $n$ by (3) on a high input.
If a final factor exceeds $r$, the last charge is at least $m$
by (3) and there are at least two high pivots, the factor degree and
the still higher raw sum. Each earlier intervening step adds at
least one to the combined charge and high count. This proves (5).

The check in `room</BT> also uses the [terminal jump](BELLMAN-JUMP.md).
When $B<m+2$ the second case above is impossible even without known
high pivots. For $r<d_0$ it is necessary that
$r+3h(r)\le L+B-2(t-1)$. The minimum of the left side occurs at $L$
or one of the intervening pivots. Omitting hidden pivots can only
relax this test. For $r\ge d_0$ test $r_*=\max(L,d_0)$ with
$u=2t-B+r_*-L$ as in that lemma.

## 3. A zero block in the last quadratic form

Consider a suffix of $j\ge2$ products whose maximum input degree
is strictly less than their minimum new pivot. The suffix factors
are available at the cut, with $n$ positive pivots. Modulo the
space there, the output is represented by a symmetric matrix of
rank at most $q=\min(2j,n)$ on these $n$ vectors. Put
$f(N,u)=Nu-u(u-1)/2$ for $0\le u\le N$. This is the cost for an
arbitrary symmetric matrix of rank at most $u$, by recording the rows
of a nonsingular principal submatrix at its actual rank.

Assume $n\ge3$ and
$$
                    2d_1>\max(r,d_0+d_2).
$$
The weights $2d_0,d_0+d_1,2d_1$ are strictly decreasing, above both
the output and the cut readouts, with all other weights smaller.
The leading $2$ by $2$ block is therefore zero, by successively
forcing its entries. Write the full matrix as
$$
 \begin{pmatrix}0&B_0\\ B_0^T&C_0\end{pmatrix},
 \qquad N=n-2,\quad s=\operatorname{rank}B_0 .
$$
The rectangular block costs $s(n-s)$ by choosing pivot rows and
columns. If $s=2$ and $d_0+d_2>r$ this cost drops by one. Indeed
the entry at $d_0+d_2$ is the unique largest remaining weight and
is also above $d_0$, so the full-row-rank block has a fixed zero.
Choose bases using $B_0$ to put it in rank normal form. The full
rank is $2s$ plus the rank of $C_0$ restricted to the kernel of
$B_0$, by eliminating the paired rows and columns. Consequently,
with $0\le s\le\min(2,N,\lfloor q/2\rfloor)$, use the maximum of
$$
 s(n-s)-[s=2,\ d_0+d_2>r]+f(N,s)
       +f(N-s,\min(N-s,q-2s)).                                   \tag{6}
$$
The middle term records the first $s$ rows of $C_0$. This includes
all rank drops. Take the smaller bound between (6) and the old
single-row argument, without adding the two savings.

For instance at $r=151$ the surviving first type below has
$n=12,q=4,(d_0,d_1,d_2)=(128,124,64)$. Even before the extra
rectangular zero, the bounds for $s=0,1,2$ are $34,38,39$.
The older cut costs at most $11\cdot10-11=99$ and its readout
costs 13. Thus $99+13+39=151<152$.

At 14 gates a candidate for $r=175$ before the extra rectangular
zero has positive pivots
$
 (320,160,155,80,75,40,35,20,15,10,5,4,2,1)
$
and final factors of degree 160. At the preceding cut use
$n=13,q=4,(d_0,d_1,d_2)=(160,155,80)$. After paying 13 units of
prefix loss the available information is at most
$132-13+14+\max(38,42,42)=175<176$. In fact the rectangular
zero costs the unit needed on the full-rank stratum, since
$160+80>175$. The [small predecessor check](window_last.py)
restores the prefixes for this example and the three below,
independently of the C++ implementation of the backward test.

## 4. Reproduction and scope

Compile [window_cut.cpp](window_cut.cpp) with a C++17 compiler.
The loss window can be turned off by supplying `-1</BT>. These runs
are deterministic in their total counts. The order of the illustrated
survivors may vary with the implementation of the hash table.

```sh
c++ -O2 -std=c++17 window_cut.cpp -o window_cut
./window_cut 12 129 7
./window_cut 13 151 7 --old-back
./window_cut 13 151 7
./window_cut 13 151 -1
./window_cut 14 175 8
python -B window_last.py
```

The program implements the full price alternatives in BELLMAN §§1–2.
The pair downset uses a suffix of each row, enlarged as earlier rows
are included. In the union multiset the degree-one cut gives defect
$-1$ before any jumps. In the second multiset pivot one is present.
These account for the two initial values of the defect in the code.
The recurrence merges equal sets using minimum charge and tests
the reverse path with its remaining allowance, as in BELLMAN §§3–4.
In the new reverse test continue checking (2) to the input, even
after the parallel suffix has ended. A real generic history in the
exchanged order passes these tests because every actual prefix has
a stored charge at most its own. Extra forward pruning at a smaller
stored charge is also safe by (3)–(5) and the jump argument applied
to that prefix with its actual continuation.

[12 and 13](window-cut-replay.txt), [14](window-fourteen-replay.txt),
[predecessor checks](window-last-replay.txt). The comparison with `--old-back</BT>
intentionally returns 1 for unresolved transitions. The other four C++ commands
return 0 after full exclusion. An invalid input or exceeded table cap
stops the program without a certificate.

| Minimum | Budget | Exposed degree counts | Remaining with old reverse test | Remaining with (2), (6) |
| ---: | ---: | --- | ---: | ---: |
| 129 | 12 | 129 × 47, 130 × 2 | 0 from the earlier check | 0 |
| 151 | 13 | 151 × 763, 152 × 164, 153 × 3 | 3 at 151 | 0 |

At fourteen, 9450, 7639 and 17 terminal transitions are exposed
at 175, 176 and 177 respectively. None pass the new reverse test.

At thirteen the last forward table without the optional projection
has 298822 states. With the projection at remaining loss at most
seven it has 33407, with identical exposed counts. The old test
retains the following three sources. The common final new pivot
is 151 and both final factor degrees are given in the last column.

| Positive degrees, decreasing | Factor |
| --- | ---: |
| 256,128,124,64,60,32,28,16,12,8,4,2,1 | 128 |
| 192,188,96,92,48,44,24,20,12,8,4,2,1 | 96 |
| 384,192,144,96,48,44,24,20,12,8,4,2,1 | 96 |

In particular the computation permits intermediates far above the
target. The obstruction gives a proper algebraic subset for every
larger degree, hence also rules out real same-degree density there.
All proofs here are classical with exact integer computations.

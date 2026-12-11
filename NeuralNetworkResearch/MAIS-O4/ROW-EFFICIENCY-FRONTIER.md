# The three-feature frontier at every cap on intermediate activation intervals

Let $q=1-S$, $v=q/3-q^2/4$, and let $A(q)$ be the row gain of the [optimized symmetric equilateral model](EQUILATERAL-ALL-SPARSITIES.md). For every $q\in[0.62499,0.94]$, the exact three-feature frontier is
$$
P_{3,2,1-q}(c)=
\begin{cases}
v & 0\le c<1/2,\\
q-3A(q) & 1/2\le c\le1.
\end{cases}
$$
Every optimizer on the upper cap interval is the common-length, common-bias equilateral model with negative off-diagonal Gram entries, up to permutation and an orthogonal transformation. Consequently $c^*(3,2,1-q)=1/2$. For five features on the same activation interval, the value is $3v$ below $1/2$ and $2v+q-3A(q)$ for $1/2\le c<1/\sqrt2$, by planar line packing. On its certified activation subinterval the [four-row comparison](SECOND-CAP-ROW-REDUCTION.md) extends the second value across $1/\sqrt2$. The part from $q=0.69999$ to $q=0.71999$ uses the [anisotropy comparison](THREE-FEATURE-ANISOTROPY-COMPENSATION.md#certified-interval-at-activation-seven-tenths).

## Summing the row inequalities

An optimizer stores all three columns, since the equilateral trial is strictly below the cost $v$ of dropping any column. Let $G$ be the Gram matrix and $\Pi$ the orthogonal projector onto its range. For each row put
$$
p_i=\frac{G_{ii}^2}{(G^2)_{ii}}=\frac{1}{1+u_i^2+v_i^2},
$$
where $u_i,v_i$ are the off magnitudes divided by $G_{ii}$. As $G\Pi=G$, the Cauchy–Schwarz inequality for row $i$ of $G$ and column $i$ of $\Pi$ gives $p_i\le\Pi_{ii}$. Thus $\sum_i p_i\le\operatorname{tr}\Pi\le2$. The [matrix rank inequality](../Formal/MAISO4RowEfficiency.lean) is checked in Lean and also handles zero rows.

For a row score with normalized own coefficient one, write $H$ for its square moment after rectification and $C$ for the target cross moment. Allowing an independent row amplitude gives gain $F=C^2/H$, with gain zero at $H=0$. At the equilateral reference $(u,v,B)=(1/2,1/2,\beta_*(q))$ and with both off signs negative, define
$$
K(q)=-\frac94 F_u(1/2,1/2,\beta_*(q))>0.
$$
On $q\in[0.71999,0.754]$, the interval certificate proves for every row of a model that can tie or beat the equilateral trial
$$
F\le A(q)+K(q)\left(\frac{1}{1+u^2+v^2}-\frac23\right).
$$
The derivative factor is the reciprocal of $\partial_u(1+u^2+v^2)^{-1}=-4/9$ at $(1/2,1/2)$. Equality holds only at the all-negative equilateral row. Summing gives $\sum_i F_i\le3A(q)$. The equilateral model attains the bound with a shared amplitude. The strict row equality characterization forces the off magnitudes to be half the own coefficient in every row. Symmetry of the Gram matrix then forces a common length, and row equality fixes the bias. Below $c=1/2$ at most two planar lines can be represented, so the known two-feature optimum gives the remaining constant value.

## Replay

The [shared interval verifier](RECIPROCAL-Q-SLABS.md) uses a different potential in this mode. It derives the upper ratio bound from the conditional one-row length bounds and the cap bound one, and covers ratios starting at zero. It multiplies $TH-C^2$ by the positive factor $(uv)^2(1+u^2+v^2)$ in the local box, where $T$ is the right side of the row inequality. In the Hessian check it uses the directions $(1,-1,0)$, $(1,1,4/3)$ and $(0,0,1)$ to separate the two off-magnitude directions from the narrow bias direction. The polynomial and its first derivatives vanish at the moving reference. Positive definiteness makes the local comparison strict elsewhere.

The exterior test bounds the full two-variable Taylor remainder of $T$, including the mixed derivative. For scores that are everywhere affine, the gain is at most $(q/2)^2+v/(1+u^2+v^2)$ by affine regression. The verifier checks $A-2K/3>(q/2)^2$ and $K>v$, which imply strict dominance throughout the affine region. It checks the remaining all-negative and reflected-atom rows by interval subdivision and the [centered sign comparison](SIGN-COMPARISON.md).

Run `python -B NeuralNetworkResearch/MAIS-O4/verify_equilateral_tangent_slab.py LO HI --row-efficiency` for each of the two endpoint intervals. Each replay certifies one activation slab. The interval between their centers $[0.735,0.74]$ replays with `--row-efficiency --width 1/4096 --jobs 5`, accepting 42 rational slabs.

The remaining intervals replay with `--row-efficiency --nonnegative-offset --width 1/8192 --jobs 3`.

| Activation interval | Accepted rational subintervals |
| --- | ---: |
| $[0.71999,0.72001]$ | 1 |
| $[0.72001,0.72999]$ | 104 |
| $[0.72999,0.73001]$ | 1 |
| $[0.73001,0.73499]$ | 41 |
| $[0.74001,0.74301]$ | 25 |
| $[0.74301,0.75]$ | 58 |
| $[0.75,0.754]$ | 58 |

| Activation interval | Local Hessian boxes | Atom pattern $(0,0)$ | Atom pattern $(0,1)$ | Atom pattern $(1,1)$ |
| --- | ---: | ---: | ---: | ---: |
| $[0.73499,0.73501]$ | 3 | 214,577 | 1,186,229 | 9,819,585 |
| $[0.73999,0.74001]$ | 1 | 219,991 | 1,184,079 | 9,430,851 |

## Limits of an efficiency-only comparison

At $q=7/10$, there are all-negative rows arbitrarily close to the equilateral row whose efficiency is still $2/3$ and whose gain exceeds $A(q)$. Hold the normalized bias at $\beta_*(q)$ and use
$$
u=1/2+t,\qquad v=\sqrt{1/2-u^2}=1/2-t-2t^2+O(t^3).
$$
Symmetry makes the first gain derivative vanish. The [exact profile checker](verify_equilateral_profile.py) brackets the stationary bias with rational endpoints and verifies $2C C_{tt}H-C^2H_{tt}>0$ on the bracket at $t=0$. Since the first derivatives of $H$ and $C$ vanish there, this is the sign of the second derivative of $C^2/H$. Thus a rowwise majorant depending only on efficiency and sharp at the equilateral row fails at this activation.

At $q=19/25$, the checker verifies $A-2K/3<\mu^2$, where $\mu=q/2$. The tangent approaches $A-2K/3$ as efficiency tends to zero. The row gain has supremum at least $\mu^2$ at every positive efficiency by taking a bias tending to infinity. Hence the tangent fails over arbitrarily large ratios at this activation.

## A compensating gain bound for tied rows

For the remaining interval $[0.754,0.76]$, set $R=18/5$ and $\epsilon=1/10000$. Continue to write $T=A+K(p-2/3)$. The row comparison uses the following bounds.

- If both off magnitudes are at most $R$, then $F\le T$, with the same equilateral equality case.
- If an off magnitude exceeds $R$, then $F<T+\epsilon$.
- If both are at most $R$ and one is at most $1/R$, then $F\le T-\epsilon$. If both are at most $1/R$, then $F\le T-2\epsilon$.

The largest column by squared length cannot have a ratio exceeding $R$, since its ratios are at most one. If there is just one row with a large ratio, its partner in that ratio sees the reciprocal ratio at most $1/R$ by $u_{ij}u_{ji}=\rho_{ij}^2\le1$. If there are two such rows, the middle column must see the largest column with a ratio greater than $R$. The largest squared length is then more than $R^2$ times both other squared lengths. Both ratios on the largest row are at most $1/R$. In each case the row with the small ratios absorbs the slack. The sum over the three rows is strictly below $\sum_i T_i$ whenever one of the large ratios occurs. This proves the same gain bound and equality characterization as above.

The `--balance-efficiency R EPS` option uses outward interval covers of these ratio domains. In each domain it changes the exterior row target by the constant shift. It checks the affine gain using the efficiency range there and the centered activation enclosure of $A-2K/3-\mu^2+(K-v)p$ plus the shift. The local Hessian still certifies the unshifted equilateral comparison.

```text
python -B NeuralNetworkResearch/MAIS-O4/verify_equilateral_tangent_slab.py 0.754 0.75999 --row-efficiency --balance-efficiency 18/5 1/10000 --nonnegative-offset --width 1/8192 --jobs 4
python -B NeuralNetworkResearch/MAIS-O4/verify_equilateral_tangent_slab.py 0.75999 0.76 --row-efficiency --balance-efficiency 18/5 1/10000 --nonnegative-offset
```

The two runs accepted 100 and one rational slabs, respectively.

## Ratio tiers through $q=0.766$

For $R_1<\dots<R_n$ use the ordinary tangent on $\max(u,v)\le R_1$. A row with maximum ratio in $(R_i,R_{i+1}]$ can exceed its tangent by at most $\epsilon_i$, where the last tier extends through the certified ratio bound. The verifier gives a deficit of at least $\epsilon_i$ on a row with one ratio at most $1/R_i$ and the other at most two.

If a single row draws slack and points to the largest length, that recipient has its other ratio at most one. If it points to the middle length, that row either sees the largest with ratio at most two or the largest sees the middle with ratio at most $1/2$. In the latter case the largest sees the shortest with ratio at most $1/R_i$ by the squared length ordering. If two rows draw slack, the middle-length row necessarily points to the largest. If the shortest points to the middle, the two squared-length bounds multiply. Thus the largest has both reciprocal bounds, one from each tier. The `--paired-tier-donors` option checks each such rectangle with shift $-(\epsilon_i+\epsilon_j)$. The default checks the larger rectangle using $R_1$ on both axes and the largest slack twice. Summation gives the same strict bound as before whenever slack is used.

The `--tied-ratio-cap R` option strengthens the exterior ratio bound. A ratio greater than $R$ toward a column of squared length $x$ implies the shorter squared length is below $x/R^2$. For $1\le x\le R^2$ the two conditional own-row losses sum to at least
$$
v(1-x/R^2)^2+\frac q3\left(\frac{x-1}{x+1}\right)^2.
$$
Use the first row alone for $x\le1$ and the second alone for $x\ge R^2$. The verifier proves all three lower bounds exceed the equilateral trial by rational interval subdivision. This excludes a ratio above $R$ from every competitive tied model.

For each row below run `python -B NeuralNetworkResearch/MAIS-O4/verify_equilateral_tangent_slab.py LO HI --row-efficiency --nonnegative-offset`, appending `--efficiency-tier R EPS` for each listed pair and the additional flags indicated.

| Activation interval | Tiers $(R,\epsilon)$ | Additional flags | Accepted slabs |
| --- | --- | --- | ---: |
| $[0.76,0.761]$ | $(69/20,3/25000)$ | `--width 1/5000 --jobs 2` | 20 |
| $[0.761,0.76199]$ | $(16/5,3/50000)$, $(17/4,27/200000)$ | `--width 1/20000 --jobs 3` | 20 |
| $[0.76199,0.762]$ | Same two tiers | | 1 |
| $[0.762,0.76399]$ | $(57/20,23/500000)$, $(33/10,93/1000000)$, $(43/10,33/200000)$ | `--width 1/24000 --jobs 4` | 48 |
| $[0.76399,0.764]$ | Same three tiers | | 1 |
| $[0.764,0.76599]$ | $(13/5,47/1000000)$, $(3,9/100000)$, $(18/5,31/250000)$, $(43/10,171/1000000)$ | `--tied-ratio-cap 7 --paired-tier-donors --width 1/28000 --jobs 3` | 65 |
| $[0.76599,0.766]$ | Same four tiers | `--tied-ratio-cap 7 --paired-tier-donors` | 1 |

## Deficit compensation through $q=0.77$

Put $D=2-\sum_j p_j$. If two rows have efficiency at most $p_R=(1+R^2)^{-1}$, the third has efficiency at most one, so $D\ge1-2p_R$. The verifier checks that $KD$ pays both allowances in that case. If exactly one row draws slack, the deficit pays its allowance $\epsilon$ whenever $D\ge\epsilon/K$. Otherwise the Gram has rank two, since rank at most one would give $D\ge1$.

In rank two let $\Pi=I-zz^\top$ be the range projector. The three nonnegative deficits $\Pi_{jj}-p_j$ sum to $D$. If row $i$ has a ratio above $R$, then $p_i\le p_R$ and $z_i^2\ge1-p_R-D$. One of the other two rows has $z_j^2\le(p_R+D)/2$, so $p_j\ge1-p_R/2-3D/2$. This is the [Lean donor bound](../Formal/MAISO4RowEfficiency.lean). Both of that donor's ratios are at most $\sqrt{1/p_j-1}$. The checker uses the slab lower bound on $K$ to enclose the donor ratios and certifies the needed deficit on the resulting square.

```text
python -B NeuralNetworkResearch/MAIS-O4/verify_equilateral_tangent_slab.py 0.766 0.76999 --row-efficiency --nonnegative-offset --tied-ratio-cap 7 --rank-deficit-donors --efficiency-tier 11/5 3/10000 --local-bias-slope 71/50 --tilted-local --width 1/18000 --jobs 3
python -B NeuralNetworkResearch/MAIS-O4/verify_equilateral_tangent_slab.py 0.76999 0.77 --row-efficiency --nonnegative-offset --tied-ratio-cap 7 --rank-deficit-donors --efficiency-tier 11/5 3/10000
```

The two replays accept 101 and two slabs, respectively.

## Efficiency thresholds across the bias hinge

The `--efficiency-deficit-tier E EPS` mode assigns slack when the efficiency $p$ is below a declared threshold $E$. This differs from thresholding the largest ratio because $p=(1+u^2+v^2)^{-1}$ depends on the sum of their squares. The exterior certificate checks the annulus with the appropriate shift and uses the exact efficiency range in the affine test. Its single-row donor bound is the preceding rank-deficit estimate with $E$ in place of $p_R$.

If two rows have cutoffs $E_i,E_j$ and allowances $\epsilon_i,\epsilon_j$, either $KD$ pays both or the third satisfies $p\ge2-E_i-E_j-(\epsilon_i+\epsilon_j)/K$. For a possible third row the verifier checks that it can pay their combined allowance on this efficiency range. With three slack rows the deficit satisfies $D\ge2-3E_1$, for $E_1$ the largest cutoff, and the verifier checks that $KD$ covers all three. These deductions apply even when a ratio threshold would understate the true efficiency of the candidate donor.

The following replays cover the bias hinge in the exact frontier. The cross-hinge local comparison checks a separate polynomial for each relevant sign choice of $B-u$ and $B-v$.

```text
python -B NeuralNetworkResearch/MAIS-O4/verify_equilateral_tangent_slab.py 0.77 0.77999 --cross-hinge --row-efficiency --nonnegative-offset --tied-ratio-cap 8 --efficiency-deficit-tier 3/20 9/20000 --width 1/12000 --jobs 3
python -B NeuralNetworkResearch/MAIS-O4/verify_equilateral_tangent_slab.py 0.77999 0.78 --cross-hinge --row-efficiency --nonnegative-offset --tied-ratio-cap 8 --efficiency-deficit-tier 3/20 9/20000
```

The two replays accept 120 slabs and one slab, respectively.

## Continuous extension through $q=0.82$

The larger-activation slabs use more than one efficiency tier. A tilted local box keeps the positive-definiteness test aligned with the bias variation. At and above $q=0.8$, the reference is in the upper bias chamber and every tilted local box lies in that chamber. The exterior bounds still cover all bias chambers.

~~~text
python -B NeuralNetworkResearch/MAIS-O4/verify_equilateral_tangent_slab.py 0.78 0.79999 --cross-hinge --row-efficiency --nonnegative-offset --local-bias-slope 4/3 --tilted-local --tied-ratio-cap 8 --efficiency-deficit-tier 23/100 3/10000 --efficiency-deficit-tier 13/100 13/20000 --width 1/6000 --jobs 2
python -B NeuralNetworkResearch/MAIS-O4/verify_equilateral_tangent_slab.py 0.79999 0.8 --upper-hinge --row-efficiency --nonnegative-offset --tied-ratio-cap 8 --efficiency-deficit-tier 23/100 3/10000 --efficiency-deficit-tier 13/100 13/20000
python -B NeuralNetworkResearch/MAIS-O4/verify_equilateral_tangent_slab.py 0.8 0.801 --upper-hinge --row-efficiency --nonnegative-offset --local-bias-slope 4/3 --tilted-local --tilted-local-box 1/125 1/250 --tied-ratio-cap 9 --efficiency-deficit-tier 2500/8741 27/100000 --efficiency-deficit-tier 100/541 3/4000 --width 1/8000 --jobs 2
python -B NeuralNetworkResearch/MAIS-O4/verify_equilateral_tangent_slab.py 0.801 0.81999 --upper-hinge --row-efficiency --nonnegative-offset --local-bias-slope 4/3 --tilted-local --tilted-local-box 1/125 1/250 --tied-ratio-cap 9 --efficiency-deficit-tier 2500/8741 27/100000 --efficiency-deficit-tier 100/541 3/4000 --width 1/8000 --jobs 3
python -B NeuralNetworkResearch/MAIS-O4/verify_equilateral_tangent_slab.py 0.81999 0.82 --upper-hinge --row-efficiency --nonnegative-offset --local-bias-slope 4/3 --tilted-local --tilted-local-box 9/500 3/250 --tied-ratio-cap 9 --efficiency-deficit-tier 2500/8741 27/100000 --efficiency-deficit-tier 100/541 3/4000
~~~

The five runs accept 120, 1, 8, 152 and 1 slabs.

## Continuous extension from $q=0.82$ to $q=0.85$

The exterior check reexpresses each moment in the centered activation variable $q-q_{\rm mid}$. Each moment has degree at most three in this variable, because the probability of a given active set is a product of three factors $q$ or $1-q$. The interval polynomial retains cancellation when accumulating the center and derivative estimates for $TH-C^2$.

Run the verifier with the common options below.

~~~text
--row-efficiency --nonnegative-offset --upper-hinge --local-bias-slope 8/5 --tilted-local --tilted-local-box 3/250 3/500 --activation-polynomial --tied-ratio-cap 10 --efficiency-deficit-tier 3/8 33/200000 --efficiency-deficit-tier 29/100 69/200000 --efficiency-deficit-tier 43/200 107/200000 --efficiency-deficit-tier 27/200 9/12500 --efficiency-deficit-tier 11/200 17/20000
~~~

| Activation interval | Additional options | Accepted slabs |
| --- | --- | ---: |
| $[0.82,0.82075]$ | --width 3/8000 --jobs 2 | 2 |
| $[0.82075,0.83537]$ | Use endpoints 0.82075 0.84999 and append --prefix-end 0.83537 --width 3/8000 --jobs 4 | 39 |
| $[0.835,0.84999]$ | --width 3/8000 --jobs 6 | 40 |
| $[0.84999,0.85]$ | Common options | 1 |

## Continuous extension from \(q=0.85\) to \(q=0.86\)

Use the same upper-chamber local box and six efficiency thresholds.

~~~text
python -B NeuralNetworkResearch/MAIS-O4/verify_equilateral_tangent_slab.py 0.85 0.85999 --row-efficiency --nonnegative-offset --upper-hinge --local-bias-slope 8/5 --tilted-local --tilted-local-box 3/250 3/500 --activation-polynomial --tied-ratio-cap 10 --efficiency-deficit-tier 2/5 135/1000000 --efficiency-deficit-tier 63/200 267/1000000 --efficiency-deficit-tier 1/4 403/1000000 --efficiency-deficit-tier 19/100 557/1000000 --efficiency-deficit-tier 1/8 758/1000000 --efficiency-deficit-tier 7/200 86/100000 --width 3/8000 --jobs 4
python -B NeuralNetworkResearch/MAIS-O4/verify_equilateral_tangent_slab.py 0.85999 0.86 --row-efficiency --nonnegative-offset --upper-hinge --local-bias-slope 8/5 --tilted-local --tilted-local-box 3/250 3/500 --tied-ratio-cap 10 --efficiency-deficit-tier 2/5 135/1000000 --efficiency-deficit-tier 63/200 267/1000000 --efficiency-deficit-tier 1/4 403/1000000 --efficiency-deficit-tier 19/100 557/1000000 --efficiency-deficit-tier 1/8 758/1000000 --efficiency-deficit-tier 7/200 86/100000
~~~

The replays accept 28 slabs and one slab, respectively.

## Sharing the single-donor budget through \(q=0.88\)

For one row drawing slack with efficiency cutoff \(E\) and allowance \(\epsilon\), either \(KD\) pays the allowance or the other two efficiencies sum to at least \(T=2-E-\epsilon/K_{\rm lo}\). For a chosen spread \(s\ge0\), either both efficiencies are at least \(T/2-s\), or one is at least \(T/2+s\). The verifier checks that each of two donors saves \(\epsilon/2\) in the first case and the larger donor saves \(\epsilon\) in the second case. The comparisons for two or three slack rows are unchanged.

Run the verifier with the common options below. Append the listed fifth-tier allowance \(\epsilon_5\) and use one spread flag per tier in the same order.

~~~text
--row-efficiency --nonnegative-offset --upper-hinge --tilted-local --activation-polynomial --tied-ratio-cap 13
--efficiency-deficit-tier 91/200 8/100000 --efficiency-deficit-tier 149/400 193/1000000 --efficiency-deficit-tier 61/200 322/1000000 --efficiency-deficit-tier 6/25 492/1000000 --efficiency-deficit-tier 31/200 EPS5
--efficiency-split-donor 13/1000 --efficiency-split-donor 1/50 --efficiency-split-donor 11/500 --efficiency-split-donor 7/250 --efficiency-split-donor 4/125
~~~

The narrow local box uses slope \(8/5\) and dimensions \(3/250,3/500\). The wider box uses slope \(9/5\) and dimensions \(1/50,9/1000\). Pass these as the bias slope and the two tilted box arguments.

| Starting and ending arguments | Local box | \(\epsilon_5\) | Additional options | Accepted slabs |
| --- | --- | --- | --- | ---: |
| 0.86 0.87999 | Narrow | \(33/40000\) | --prefix-end 1174993/1350000 --width 3/8000 --jobs 4 | 28 |
| 0.87 0.87999 | Narrow | \(33/40000\) | --prefix-end 0.87296 --width 3/8000 --jobs 4 | 8 |
| 0.87296 0.875 | Wider | \(33/40000\) | --width 3/8000 --jobs 3 | 6 |
| 0.875 0.87999 | Wider | \(8/10000\) | --width 3/8000 --jobs 4 | 14 |
| 0.87999 0.88 | Narrow | \(8/10000\) | Defaults | 1 |

The first prefix ends at \(1174993/1350000>0.87\), so the two prefixes overlap and the runs cover the whole interval.

The [moving anisotropy comparison](THREE-FEATURE-ANISOTROPY-COMPENSATION.md#continuous-extension-through-activation-067624) covers \([0.62499,0.69999]\). The replays [from activation 0.88 to 0.90](ROW-EFFICIENCY-Q88-Q90.md), [from 0.90 to 0.91](ROW-EFFICIENCY-Q90-Q91.md), and [from 0.91 to 0.94](ROW-EFFICIENCY-Q91-Q935.md) complete the comparison through \(q=0.94\). The final replay page also gives an activation anchor on \([0.94999,0.95]\).

### A critical-cap bound for additional features

Let \(\bar q\in(0.91829148,0.91829149)\) be the [padded equilateral stability threshold](EQUILATERAL-LOCAL-STABILITY.md#local-stability-when-additional-columns-are-allowed). For every \(m\ge4\) and \(\bar q\le q\le0.94\),
\[
c^*(m,2,1-q)\ge1/\sqrt2.
\]
Indeed, for \(1/2\le c<1/\sqrt2\) at most three planar columns are nonzero. The three-feature plateau therefore gives \(P_{m,2,1-q}(c)=q-3A(q)+(m-3)v\). Smaller caps have a strictly greater loss by the first packing jump. At \(c=1\), adding one column along a direction of negative second variation gives a strictly smaller loss for \(q>\bar q\). At \(q=\bar q\) the cubic perturbation gives the same strict decrease. The argument also applies on the independent interval \([0.94999,0.95]\) with the exact three-feature anchor.

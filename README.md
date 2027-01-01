# O3: Identifiability and sample complexity of nonnegative dictionary learning

This project adapts Minrui Xu's formalization. The original mathematical exposition is [v1, 10.5281/zenodo.25079690](https://doi.org/10.5281/zenodo.25079690). The deposited [v2, 10.5281/zenodo.25295554](https://zenodo.org/records/25295554) preserves that exposition and supplies the original end-to-end Lean 4.24 reproduction ZIP. That exact ZIP has Zenodo MD5 `cf3291c9b00241db5481ffecebbc37ad` and independently calculated SHA256 `069306ccb994e318c8c2a401630c4f0d4af4c290612d8c78b8145f7d20df62de`. Zenodo lists the archive under **CC BY 4.0**; this adaptation retains it, as well as original author's credit. The [fixed GitHub source tree](https://github.com/nuodeng33/open-math-lean-studies/tree/3f64333b89b684544f574144e7d41503013deb8b/NeuralNetworkResearch/release/lean-2026-12-16/mais-o3) contains the original source package.

The nine underlying real algebraic elimination sources are credited to the published original [upstream development](https://github.com/nuodeng33/open-math-lean-studies/tree/942a443e9148528cafe9153993db879b139eb929/NeuralNetworkResearch/Formal); `QETools` adapts a finite tuple binder used in O4. The earlier research snapshot is historical, not the exact input of this Lean port. Mathlib and its dependencies are separately pinned upstream packages, with their own licensing intact.

This project ports the original 90 modules to Lean `v4.37.0-rc1` and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. It adds a small split-definition helper for compatibility. Exact solver, hypotheses, numerical constants, and theorem declarations are retained. In particular the general-law criterion is limiting; finite exact algebraic decision applies to finite algebraically named inputs, and the rare-solo event provides a lower bound on the full failure probability.

## Three disjoint Comparator scopes

- Core (`comparator.o3.core.json`, 61 endpoints): recovery and live merging, finite-ray and limiting grid criteria, rank bounds, sampling guarantees and a Gaussian obstruction.
- Matched examples (`comparator.o3.examples.json`, 16 endpoints): all four specified examples from §4.
- Finite algebraic decisions (`comparator.o3.algebraic.json`, six endpoints): effective decision and a rational-name proof-level output; no performance or generic executable claim.

All three configurations point to the original `O3Release` solution. Each contains its own statement-only Challenge; proof placeholders there are not imported by the solution. The union is exactly the original 83 checked names. The 4.37 port replay used Lean `--trust=0` and the pinned standard axioms; local source and type checks are not a claim of official Palomar verification. This revision documents the core and matched-example scopes. The algebraic selection is independent.

AI assisted exploration, proof development, verification, and porting under the author's direction. This is not a statement of human peer review.

## Core results for nonnegative dictionary learning

The [core selection](comparator.o3.core.json) asks when **every** global minimizer recovers a reference dictionary and when **every** global minimizer has a live atom combining two reference atoms. These are separate questions. The conclusions concern the objective itself, independently of how an optimizer is found. The theorem names below omit the common `Dictionary.` prefix in [the core statements](ChallengeRanksCompact2.lean).

### Model and two questions

Work in a real inner product space. A dictionary $U$ has $m$ unit columns, with repetitions allowed. For observation $y$ and regularization $\lambda>0$, the code $z$ is constrained coordinatewise to be nonnegative. Write $Uz=\sum_j z_j U_j$. The loss and population risk are

$$
L_U(y)=\min_{z\ge0}\left(\tfrac12\|y-Uz\|^2+\lambda\sum_j z_j\right),
\qquad R_\mu(U)=\mathbb E_{Y\sim\mu} L_U(Y).
$$

Use a Borel probability law $\mu$ with finite second moment. In finite dimension, with nonempty unit sphere, a global risk minimizer exists at every width (`optimal_exists`). We use this setting for the population comparisons below. All competing dictionaries have the same width.

* **Recovery at tolerance $\varepsilon$** means that a permutation $\tau$ matches each reference column $V_i$ to a learned column with $\langle U_{\tau(i)},V_i\rangle\ge1-\varepsilon$. At zero tolerance this is equality up to permutation.
* A slot $j$ is **live** if there is a measurable set of positive probability on which, for each observation, **some** minimizing code has $z_j>0$. It is **required** if on such a set **every** minimizing code has $z_j>0$. For fixed $U,j$ the set of observations where every minimizing code uses $j$ is open (`required_open`).
* A **live merge** requires a live slot $w=U_j$ and two reference indices $i<k$. With $u=V_i$ and $v=V_k$, some $a,b\ge\delta$ must satisfy $\|w-au-bv\|\le\varepsilon$, and both $\langle w,u\rangle$ and $\langle w,v\rangle$ must be at most $1-\delta$. Thus $\varepsilon$ controls distance to a combination. The margin $\delta$ sets both a coefficient floor and a minimum alignment deficit from each reference atom.

**Boundary at zero margin.** Both exact merge criteria allow $\delta=0$. Even at $\varepsilon=\delta=0$, an unchanged atom $w=u$ qualifies with $(a,b)=(1,0)$. For instance, take two orthogonal reference atoms and data entirely on the first ray at radii above $\lambda$. Every optimal width-two dictionary contains the live first atom, so the finite-ray test reports a live merge. To require a positive contribution from each reference atom, take $\delta>0$.

### The cost of missing a direction

For $r=\|y\|$ and $x_+=\max(x,0)$, the minimum of $(r-t)_+^2/2+\lambda t$ over $t\ge0$ is $\rho_\lambda(r)=[r^2-(r-\lambda)_+^2]/2$. It lower-bounds $L_U(y)$. At $r\le\lambda$ only the zero code minimizes. Above the threshold equality holds exactly when $U$ contains $y/r$, and then every positively used column equals $y/r$. For a minimizing code, attaining the bound is equivalent to $\|y-Uz\|\le\lambda$.

More quantitatively, if every column used by a nonnegative code has inner product at most $d\ge0$ with the data direction (taken as zero at the origin), its residual norm is at least $(r-d\sum_j z_j)_+$. For $d>0$ its cost is at least $\rho_{\lambda/d}(r)$. When $0<d\le1$ and $\lambda\le dr$, the penalty for this restriction is bounded below by the difference

$$
\rho_{\lambda/d}(r)-\rho_\lambda(r)
=\lambda(1/d-1)\left[r-\lambda(1+1/d)/2\right].
$$

These are `scalar_minimum`, `projected_residual`, `radial_bound`, `directional_bound`, `directional_gap`, `radial_iff`, `low_unique`, `used_on_ray` and `radial_residual_iff`.

A nonnegative code minimizes exactly when the residual $q=y-Uz$ satisfies $\langle q,U_j\rangle\le\lambda$ for all $j$, with equality wherever $z_j>0$. All minimizing codes give the same fit. The residual is a nearest point to $y$ in the intersection of these half-spaces. The loss obeys $|L_U(y)-L_U(x)|\le\max(\|y\|,\|x\|)\|y-x\|$ (`kkt_iff`, `unique_fit`, `dual_projection`, `loss_lipschitz`).

One can choose a minimizing code with linearly independent support. For an independent subset $J$, let $G$ be its Gram matrix, $b_j=\langle y,U_j\rangle-\lambda$ on $J$, and $p=G^{-1}b$. Accept $J$ if $p\ge0$ and its zero extension satisfies the residual inequalities. Some subset passes, and every passing subset yields a minimizing code and loss $(\|y\|^2-b^\top p)/2$. The signs of the proposed weights and residual slacks partition the observations into finitely many cells. One passing subset per occupied cell suffices to integrate this quadratic there and sum the integrals for $R_\mu(U)$ (`independent_optimum`, `accept_exists`, `accept_minimizes`, `accept_value`, `truncated_moments`).

### When the active rays fit

A finite set $A$ of unit vectors lists the active rays if each occurs with positive probability as $Y/\|Y\|$ above $\lambda$ and the list exhausts that event almost surely. The radii may vary continuously, and observations of norm at most $\lambda$ impose no directional constraint. The rays **fit the budget** if such a list exists with $|A|\le m$.

When they fit, the minimum risk is the radial benchmark $\mathbb E_\mu\rho_\lambda(\|Y\|)$. A dictionary is optimal exactly when it includes every member of $A$. A slot of an optimum is live exactly when its direction belongs to $A$, including repeated copies (`finite_activity`). This gives two exact tests.

1. For any subset $I$ of reference indices let $C_I$ be the union of their caps $\{w:\|w\|=1,\ \langle w,V_i\rangle\ge1-\varepsilon\}$. **Every optimum recovers** exactly when for every $I$,

   $$
   |I|\le |A\cap C_I|+(m-|A|)\,\mathbf 1_{\{C_I\text{ covers the unit sphere}\}}.
   $$

   This is Hall's matching condition with the smallest possible count in each union. For any one union that misses a direction, all spare slots can be placed outside it. The same minimum-count argument works for any predicate on directions (`sharp_padding`, `finite_recovery`).
2. **Every optimum has a live merge** exactly when some $w\in A$ meets the merge inequalities for some $i<k$ (`finite_merge`). A spare column that meets the inequalities but lies outside $A$ is never live.

When **no** such list fits, every optimum has risk strictly above the radial benchmark, all its columns are distinct, and **every slot is required** (`excess_activity`). In particular, adding independent centered Gaussian noise of positive variance in each coordinate in dimension $n\ge2$ gives distinct, required slots at every optimum (`gaussian_corollary`).

### A limiting test using the full law

Use the maximum column distance between dictionaries. For $m>0$ the recovery score is the minimum over permutations of the worst deficit $1-\varepsilon-\langle U_{\tau(i)},V_i\rangle$. For $m\ge2$ the merge score is the minimum over slots $w=U_j$ and pairs $u=V_i,v=V_k$ with $i<k$ of

$$
Q(u,v,w)=\max\left\{\operatorname{dist}(w,\{au+bv:a,b\ge\delta\})-\varepsilon,\ \langle w,u\rangle-1+\delta,\ \langle w,v\rangle-1+\delta\right\}.
$$

Both scores are 1-Lipschitz (`recover_lip`, `merge_lip`). The merge score measures geometry alone.

At each level $\ell$ put $t=2^{-\ell}$. Choose $B\ge1$ with $\mathbb E[\|Y\|^2\mathbf 1_{\{\|Y\|>B\}}]/2\le t/2$. Use measurable rounding to finitely many values, sending observations outside the ball to zero and moving points inside by at most $t/[2(B+1)]$. Form $F_\ell(U)$ by summing the loss at each rounded value times the true probability of its cell. Take a finite net of dictionaries with covering radius at most

$$
h=\min\{t,\ \lambda t/(B+1)^3,\ 2\lambda\sqrt t/(B+1)^2\}.
$$

Such schemes exist. For **any** such scheme and **any** 1-Lipschitz score $s$, all population optima satisfy $s\le0$ exactly when the following test holds (`scheme_exists`, `theorem_two`).

> For each integer $j\ge1$ there exists a level $\ell\ge1$ at which every net dictionary with $s(U)\ge1/j-h$ has $F_\ell(U)$ strictly greater than the net minimum plus $3t$.

Applying the test to the recovery score characterizes recovery by all optima (`recover_full`). Applying it to the merge score characterizes live merging by all optima **under the additional hypothesis that the active rays cannot fit in $m$ slots** (`merge_full`). That hypothesis ensures all slots of an optimum are live. Each level uses finite sums, while the full criterion quantifies over arbitrarily fine score margins.

### Quantitative conditions for recovery and live merging

In $\mathbb R^n$, draw a support $S$ from a probability law $\pi$, independently draw i.i.d. real coefficients $X_i$ with law $F$ and finite second moment, and let $\mu$ be the law of $\sum_{i\in S}X_iV_i$. Write $\mu_v$ for the law after adding independent centered Gaussian noise of variance $v\ge0$ per coordinate. Set $E(T)=R_\mu(T)-\mathbb E_\mu\rho_\lambda(\|Y\|)$. For any clean law with finite second moment and any fixed dictionary,

$$
0\le R_{\mu_v}(T)-R_\mu(T)\le nv/2
$$

(`comparison`). The following conditions compare a clean risk bound, including this noise allowance, with the cost of missing a particular event.

**Singletons force recovery** (`Sparse.sufficient_recovery`). Suppose the absolute inner products of reference columns at different indices are at most $c$, $\lambda\le a/4$, and $0<\varepsilon<\min\{1/2,(1-c)/4\}$. Each atom must occur **alone** with coefficient at least $a$ often enough. If for every $i$,

$$
\Pr(S=\{i\})F([a,\infty))\ge\gamma,\qquad
E(V)+nv/2<\gamma\lambda\varepsilon a/2,
$$

then every population optimum for $\mu_v$ recovers $V$ at tolerance $\varepsilon$. A large marginal inclusion probability by itself gives no such singleton bound.

**Pairs force a live merge** (`Sparse.sufficient_live_merge`). Fix $i<k$ with $V_i+V_k=2cw$, where $\|w\|=1$ and here $0<c<1$ describes the bisector. Take $a>0$, $\lambda\le 2ac/4$, $0<\varepsilon\le\min\{1/2,(1-c)/2\}$ and $h\le c\varepsilon/4$. Let $p$ be the probability of exactly that pair with both coefficients in the stated interval. If **some** width-$m$ competitor $T$ satisfies

$$
p=\Pr(S=\{i,k\})F([a,a(1+h)])^2,\qquad
E(T)+nv/2 < p\,\lambda(2ac)\varepsilon^2/16,
$$

then every population optimum for $\mu_v$ has a column within $\varepsilon$ of $w$ that merges this pair with margin $\delta=(1-c)/2>0$. The same slot is live under the noisy law and can be used by a minimizing code on a positive-probability part of the specified clean pair event. This conclusion tracks the support event even if other supports can generate identical observations.

### Recovery with a lower singular-value bound

The full-rank result (`Rank.full_rank`) allows objective slack. Assume $X_i\ge0$ almost surely, $\|Vx\|\ge s\|x\|_2$ for **all real** $x$ with $s>0$, and $|\langle V_i,V_k\rangle|\le c$ for $i\ne k$. Use the singleton lower bound above with $a,\gamma>0$. Let $M_i=\Pr(i\in S)\mathbb E X_i\ge\alpha>0$ and $A=\sum_i M_i>0$. Consider any dictionary $U$ satisfying $R_{\mu_v}(U)\le R_{\mu_v}(V)+g$ for $g\ge0$. Define

$$
\begin{aligned}
B&=A+(nv/2+g)/\lambda, & e&=2\sqrt{\lambda B/\gamma}/a, & H&=2B/(a\gamma),\\
K&=2\sqrt m\,H/s, & D_0&=K(eA+\sqrt{2\lambda B}),\\
D&=(B-A+D_0+Ae)/\alpha, & \varepsilon_*&=1-(1-e)/(1+D).
\end{aligned}
$$

If $\sqrt m\,e\le s/2$, $e<1$ and $\varepsilon_*<(1-c)/4$, then $U$ recovers $V$ at tolerance $\varepsilon_*$. These tests use the displayed error and slack bounds directly.

The linear algebra behind the result applies to any nonnegative coefficient columns $C_i$ of mass at most $H\ge0$ with $\|V_i-UC_i\|\le e$ and $0\le\sqrt m\,e\le s/2$. The matrix $C$ is invertible. Both $|\sum_j z_j|$ and $\sum_j|z_j|$ are at most $K\|Uz\|$ for signed $z$. If $\sum_i M_i\sum_j(C_i)_j\le B+D_0$, then each column has mass at most $1+D$ (`Rank.invertible`, `Rank.inv_estimate`, `Rank.bounded_inverse`, `Rank.mass_cap`).

At $B=A$, the tolerance is bounded by $[e(1)+D(1)]\sqrt\lambda$ with the prefactor evaluated at $\lambda=1$ (`Rank.fixed_rate`). For fixed full-rank $V$, $m>0$, nonnegative coefficients with finite second moment and the positive singleton bounds, take $\alpha=\gamma a$. As $\lambda$ tends to zero through positive values with $v/\lambda\to0$ and $g/\lambda\to0$ for nonnegative slack, the tolerance tends to zero and eventually applies simultaneously to all dictionaries meeting the objective bound (`Rank.vanishing`).

### Population guarantees and empirical risk

For $N>0$ independent observations, the empirical risk is $\widehat R_N(U)=N^{-1}\sum_{i=1}^N L_U(Y_i)$. Fix a population minimizer $W$. A **positive population gap** $g$ means every dictionary failing recovery at tolerance $\varepsilon$ has risk at least $R_\mu(W)+g$. For $m>0$, if all population minimizers recover at a stricter tolerance $\varepsilon_0<\varepsilon$, such a gap exists. It can be chosen as $1$ or as $F_\ell(P)-F_\ell(Q)-3t$ for two net dictionaries at one level $\ell\ge1$ of any scheme above (`Samples.certified_gap`).

For a law on $\mathbb R^n$ with finite second moment and such a gap, take $0<\eta\le1$. Choose $B\ge1$ with $\mathbb E[\|Y\|^2\mathbf 1_{\{\|Y\|>B\}}]/2\le\eta g/64$. The sample bound is

$$
r=\min\{1,2\lambda/B,g\lambda/(12B^3)\},\qquad
N\ge\frac{8B^4}{g^2}\left[nm\log(1+2/r)+\log(8/\eta)\right].
$$

With probability at least $1-\eta$, simultaneously $|\widehat R_N(U)-R_\mu(U)|\le21g/64$ for every $U$ and **every empirical global minimizer recovers** at tolerance $\varepsilon$ (`Samples.sample_recovery`).

There is also an exact formula for finite active rays. Let $p_0=\Pr(\|Y\|\le\lambda)$ and $p_u$ be the above-threshold probability of ray $u$. For $J\subseteq A$ the probability of observing exactly the rays in $J$ above threshold is

$$
\sum_{K\subseteq J}(-1)^{|J|-|K|}\left(p_0+\sum_{u\in K}p_u\right)^N.
$$

When $|A|\le m$, summing these probabilities over the subsets $J$ that pass the Hall test with $J$ replacing $A$ gives the exact probability that all empirical minimizers recover (`Samples.occupancy_exact`, `Samples.hall_probability`).

### A rare singleton forces exponential sample complexity

For integers $t\ge2$ and $\ell\ge1$, take a center coordinate axis and $t$ groups of $\ell$ partner axes in dimension $1+t\ell$. For each group, add one atom equal to the normalized sum of its axes and the center. The dictionary width is $m=1+t(\ell+1)$. Use unit coefficients and zero noise. The center singleton has probability $a=2^{-(m+3)}$. Each group together with the center has probability $b=1/(4t^2\ell)$, each partner singleton has probability $(t-1)b$, and the remaining mass is divided equally among the added atoms' singletons.

Supports have size at most $\ell+1$, coherence is at most $1/\sqrt{\ell+1}$, and the maximum conditional inclusion probability $\Pr(j\in S\mid i\in S)$ over $i\ne j$ is $1/t$. **Every marginal inclusion probability, including the center's, is at least $1/(4m)$**, even though seeing the center alone is exponentially rare (`Rare.original`, `Rare.support_count`, `Rare.coherence`, `Rare.marginal_min`, `Rare.cooccurrence`).

At $\lambda=1/2$ every population minimizer equals the reference up to permutation. The group observations point along the added atoms. If the center singleton is missed, an empirical minimizer can omit the center and fail recovery at tolerance $1/10$. Thus $(1-a)^N$ is a **lower bound** on the probability that at least one empirical minimizer fails. Other omissions can also cause failure. For $0<\eta<1$, probability at least $1-\eta$ that **every** empirical minimizer recovers at tolerance $1/10$ requires

$$
N\ge (2^{m+3}-1)\log(1/\eta)
$$

(`Rare.population`, `Rare.failure_mass`, `Rare.exponential`).

### A two-dimensional Gaussian obstruction

Choose either coordinate atom $e_1$ or $e_2$ with equal probability and unit coefficient. Add independent $Z\sim N(0,vI_2)$. For

$$
0<v\le1/400,\qquad 0<\lambda\le\exp[-1/(8v)],
$$

**no population minimizer recovers** the two coordinate atoms at tolerance $1/200$ (`Tilt.physical`, `Tilt.obstruction`). Here $v$ is the variance. The obstruction persists when the exact data law is known.

Indeed, any recovering dictionary has loss at least $1/128$ on $e_1+z$ whenever $\|z+e_2/3\|<1/24$, giving risk at least $\exp[-9/(128v)]/(294912v)$. The tilted columns $(\sqrt3/2,-1/2)$ and $(-1/2,\sqrt3/2)$ give loss at most $6\lambda$ on $e_i+z$ for either $i$ whenever $\|z\|\le1/2$. The exact weighted tail is $\mathbb E[(1+\|Z\|^2)\mathbf 1_{\{\|Z\|>1/2\}}]=(5/4+2v)\exp[-1/(8v)]$. Under the displayed bounds the tilted dictionary has risk below $19\exp[-1/(8v)]$, strictly below the recovering lower bound (`Tilt.low_cost`, `Tilt.lower`, `Tilt.cmp_cost`, `Tilt.tail_integral`, `Tilt.upper`).

## Matched examples in §4

The [16 statements](comparator.o3.examples.json) in `Dictionary.Trials` ask what can be inferred from absolute inner products or a few support probabilities. Each comparison holds those statistics fixed and changes either the sign of an atom or the partners that occur together.

Each [design](TrialLaw.lean#L17) gives probability $a$ to each of $m$ singleton supports and $b$ to each of $q$ designated pairs of distinct indices, with $ma+qb=1$. Indices start at zero. The observation is the sum of the selected reference atoms. [`physical`](TrialLaw.lean#L67) realizes this law in the sparse model with every selected coefficient equal to one and Gaussian noise variance zero.

For observation $s$, the [coding loss](Coding.lean#L33) is the minimum of $\|s-Wz\|^2/2+\lambda\sum_i z_i$ over nonnegative codes $z$. The conclusions hold for **every** [population optimum](Population.lean#L52), meaning any dictionary $W$ that minimizes expected coding loss among dictionaries of the same width as the reference $V$. All columns have unit norm. The first three comparisons hold for **every** $0<\lambda\le 1/2$. The fourth uses **only** $\lambda=4/5$.

- **Exact recovery** means equality of the columns up to permutation. A [recovery obstruction](HallTest.lean#L20) at $\eta$ rules out even a permutation in which every matched pair has signed inner product at least $1-\eta$.
- A [live atom](Population.lean#L55) is a learned column used with positive weight by at least one minimizing code for each observation in a measurable set of positive probability. Proximity refers to Euclidean distance.
- A [live merge](Merge.lean#L123) at $(\varepsilon,\delta)$ requires a live atom $w$ and two distinct reference indices with columns $u,v$. For some $\alpha,\beta\ge\delta$, the [merge conditions](Merge.lean#L106) require $\|w-\alpha u-\beta v\|\le\varepsilon$ and both inner products with $w$ to be at most $1-\delta$. Thus $\varepsilon=0$ requires an exact linear combination.

### 1. Triangle — a merge can coexist with exact recovery

Write $x=(1,0)$, $y=(0,1)$, $t=(3,4)/5$ and $u=(3,-4)/5$. Take $a=1/1000$, $b=997/1000$ and pair $\{0,1\}$. The [entrywise absolute Gram matrices agree](TrialTriangle.lean#L39), with maximum off-diagonal magnitude $3/5$ attained at $(0,2)$.

- **A** uses $(t,u,x)$. The pair sums to $6x/5$. Every optimum [recovers A exactly and has a live merge](TrialTriangle.lean#L45) at $(0,1/10)$. The recovered third atom is live and already equals $5(t+u)/6$.
- **B** uses $(t,-u,x)$. The pair sums to $8y/5$. Every optimum [has a live atom at distance less than $1/10$ from $y$](TrialTriangle.lean#L76), fails recovery at $\eta=1/10$ and has a live merge at $(0,1/10)$.

The [triangle margin](O3Release.lean#L16) bounds the slack in a **loss comparison for B**. With $d=199/200$,

$$
b\lambda(1/d-1)\left(8/5-\lambda(1+1/d)/2\right)-a(17\lambda/5)
\ge \frac{1667013}{792020000}\lambda>0.
$$

If all columns used by a minimizing code for the pair had inner product at most $d$ with $y$, the first term would lower-bound the pair's weighted excess loss over the best loss attainable by storing $y$. The subtracted term bounds the total weighted singleton loss of [the comparison dictionary](TrialTriangle.lean#L61) $(x,-u,y)$, which stores $y$. The positive slack [forces](TrialForce.lean#L52) a live atom with inner product above $d$, giving the distance bound.

### 2 and 3. Same support statistics, different partners

Each comparison keeps its dictionary fixed. The **inner** pairs are $\{0,1\},\{2,3\}$ and the **crossed** pairs are $\{0,2\},\{1,3\}$. Both designs use $a=1/10000$. For random support $S$, the [matching statistics](TrialStats.lean#L21) are each inclusion probability $p_i=\Pr(i\in S)$, each conditional solo rate $\Pr(S=\{i\}\mid i\in S)=a/p_i$, and the single maximum $\max_{i\ne j}\Pr(j\in S\mid i\in S)=b/(a+b)$. The first four indices have $p_i=a+b$ and any remaining indices have $p_i=a$. Individual partner probabilities change.

#### 2. Two orthogonal planes

Use [six atoms](TrialPlanes.lean#L43) in two orthogonal coordinate planes, ordered as $(t_1,u_1,t_2,u_2,x_1,x_2)$, where subscripts indicate the plane. Here $b=9994/20000$ and [the support statistics agree](TrialPairs.lean#L64).

- **Inner** sums point along $x_1,x_2$. Every optimum [recovers exactly](TrialPlanes.lean#L60).
- **Crossed** sums point along $(V_0+V_2)/\sqrt{2}$ and $(V_1+V_3)/\sqrt{2}$. For each of these unit directions there is a [live atom at distance less than $3/20$](TrialMixed.lean#L56). [Recovery fails](TrialMixed.lean#L70) at $\eta=1/10$. The selected statements make no claim about live merges in this comparison.

#### 3. Antipodal axes

Use $(x,-x,y,-y)$ with $b=9996/20000$. Again [the support statistics agree](TrialPairs.lean#L41).

- **Inner** sums vanish. Every optimum [recovers exactly and has no live merge](TrialAxes.lean#L32) for any $\varepsilon<1$ and $\delta>0$.
- **Crossed** sums point along $\pm(x+y)/\sqrt{2}$. Each direction has a [live atom at distance less than $1/10$](TrialCross.lean#L31). Every optimum [has a live merge at $(0,1/10)$ and fails recovery](TrialCross.lean#L45) at $\eta=1/10$.

### 4. Two atoms — the pair sum crosses the penalty

At $\lambda=4/5$, take $v=(12,5)/13$, $r=(12,-5)/13$, $a=1/100000$ and $b=99998/100000$ for pair $\{0,1\}$. The [entrywise absolute Gram matrices agree](TrialTwo.lean#L45), with off-diagonal magnitude $119/169$.

- **A** uses $(v,r)$. The sum $24x/13$ has norm above the penalty. Every optimum [has a live merge at $(0,1/20)$ and fails recovery](TrialTwo.lean#L69) at $\eta=1/20$.
- **B** uses $(v,-r)$. The sum $10y/13$ has norm below the penalty. Every optimum [recovers exactly and has no live merge](TrialTwo.lean#L49) for any real $\varepsilon$ and any $\delta>0$.

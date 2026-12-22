# Gate 4 Blind Review Report — `StructureCompetition` (`INTRINSIC` P0/P1)

**Reviewer Role**: Independent Blind Reviewer (Gate 4)  
**Target Directory**: `/workspace/monograph-lean437/`  
**Date**: 2026-12-22 (UTC+8)  
**Verdict**: **`PASS`**

---

## 1. Scope & Blind-Review Compliance

In strict accordance with the Gate 4 blind-review protocol, this review inspected **only** the Lean 4 source files:
- `StructureCompetition.lean`
- `StructureCompetition/Basic.lean`
- `StructureCompetition/MenuError.lean`
- `StructureCompetition/FiniteCover.lean`
- `StructureCompetition/OpenLocus.lean`
- `StructureCompetition/Components.lean`
- `StructureCompetition/Presentation.lean`
- `StructureCompetition/NormRobustness.lean`
- `StructureCompetition/Perturbation.lean`
- `Audit/Axioms.lean`
- `Audit/Statements.lean`

All author prose, external manuscripts, markdown documentation, and in-file comments/docstrings were excluded (all `.lean` files were programmatically comment-stripped prior to code and signature inspection). Every read-back below is derived strictly from the Lean type signatures and definitions.

---

## 2. Cold Mathematical Read-Back of Definitions

### 2.1 `StructureCompetition/Basic.lean`
Let $(X, d)$ be a pseudometric space and $S : iota 	o mathcal{P}(X)$ an indexed family of subsets of $X$.
- `closedAttainable S h`: $overline{S_h} subseteq X$.
- `globalClosure S`: $overline{igcup_{h in iota} S_h} subseteq X$.
- `strategyErr S h x`: $e_h(x) := operatorname{dist}(x, overline{S_h}) in mathbb{R}$.
- `menuPointErr S T hT x`: for a finite nonempty $T subseteq iota$, $min_{h in T} e_h(x)$ (via `Finset.inf'`, so $T = emptyset$ is structurally impossible).
- `menuErr S K T hT`: $sup_{x in K} min_{h in T} e_h(x)$.
- `W S K j`: $W_j(S, K) := inf { operatorname{menuErr}(S, K, T) : T subseteq iota 	ext{ finite},, T 
eq emptyset,, |T| le j }$.
  - Verified: $T = emptyset$ is excluded (`hT : T.Nonempty`), and $|T| le j$ is enforced (`T.card ≤ j`).
- `W_inf S K`: $W_infty(S, K) := sup_{x in K} operatorname{dist}!left(x, overline{igcup_{h in iota} S_h}ight)$.
- `E_fixed S K`: $W_1(S, K)$.
- `Gamma S K`: $Gamma(S, K) := W_1(S, K) - W_infty(S, K)$.

### 2.2 `StructureCompetition/OpenLocus.lean` & `Components.lean`
Let $P, X$ be topological spaces and $f : P 	o X$.
- `IsOpenAtInTarget f p`: $orall U in mathcal{N}(p),, f(U) in mathcal{N}_{overline{f(P)}}(f(p))$ (using `nhdsWithin (f p) (closure (Set.range f))`). Since $f(U) subseteq overline{f(P)}$, this means precisely that $f(U)$ is a neighborhood of $f(p)$ in the subspace topology of $overline{f(P)}$.
- `openLocus f`: $O_f := { p in P : 	ext{IsOpenAtInTarget } f, p }$.
- `robustLocus f`: $R_f := operatorname{int}(O_f)$.
- `restrictToTarget f U`: the corestriction $U 	o overline{f(P)}$, $p mapsto f(p)$.
- `componentSet f c`: for $c in pi_0(R_f) = 	ext{ConnectedComponents}(R_f)$, the corresponding connected component $C_c subseteq R_f subseteq P$.

### 2.3 `StructureCompetition/NormRobustness.lean`
Let $X$ be a real vector space.
- `RealNorm X`: a function $N : X 	o mathbb{R}$ satisfying:
  1. `map_add_le'`: $N(x + y) le N(x) + N(y)$,
  2. `map_smul'`: $N(c cdot x) = |c| cdot N(x)$ for all $c in mathbb{R}$,
  3. `eq_zero_of_map_eq_zero'`: $N(x) = 0 implies x = 0$.
  This is the exact standard definition of a norm on a real vector space (from which $N(0)=0$, $N(-x)=N(x)$, $N(x) ge 0$ are proved).
- `WithNorm N`: a type synonym for $X$ equipped via `NormedAddCommGroup.ofCore` and `NormedSpace.ofCore` with the exact norm $|x| = N(x)$ and metric $d_N(x, y) = N(x - y)$.
- `WithNorm.W_norm N B j` and `WithNorm.W_inf_norm N B`: $W_j$ and $W_infty$ computed in the normed space `WithNorm N`, where **both** the target set $K = S_N := { x in X : N(x) = 1 }$ (`Metric.sphere (0 : WithNorm N) 1`) and the distance function are induced by the quantified norm $N$. No ambient-metric leakage occurs.

---

## 3. Cold Mathematical Read-Back of Major Theorems

### 3.1 `MenuError.lean`
- `lipschitzWith_strategyErr`, `lipschitzWith_infDist_globalClosure`, `lipschitzWith_menuPointErr`: $e_h$, $operatorname{dist}(cdot, overline{igcup_h S_h})$, and $min_{h in T} e_h$ are all $1$-Lipschitz.
- `exists_max_menuPointErr`, `exists_max_infDist_globalClosure`: on any compact nonempty $K subseteq X$, both `menuErr` and `W_inf` are attained as maxima on $K$.
- `W_antitone`: for nonempty $iota$, compact nonempty $K$, and $1 le j_1 le j_2$, $W_{j_2}(S, K) le W_{j_1}(S, K)$.
- `tendsto_W_atTop`: for nonempty $iota$, compact nonempty $K$, and every $S_h$ nonempty, $lim_{j 	o infty} W_j(S, K) = W_infty(S, K)$.
- `nonattainment_example`: on $K = [0, 1] subseteq mathbb{R}$ with $S_i = [0, 1 - 1/(i+1)]$ ($i in mathbb{N}$), $W_1(S, K) = 0$ while $K 
otsubseteq overline{S_i}$ for all $i$.
- `arbitrary_split_example`: on $K = {-1, 1} subseteq mathbb{R}$, $Gamma({mathbb{R}}, K) = 0$ whereas $Gamma({[0, infty), (-infty, 0]}, K) = 1$.

### 3.2 `FiniteCover.lean`
- `exists_attaining_menu`: for finite nonempty $iota$ and $j ge 1$, the infimum in $W_j(S, K)$ is attained by some nonempty $T subseteq iota$ with $|T| le j$.
- `W_le_iff_closed_nbhd_cover`: for finite nonempty $iota$, compact nonempty $K$, $j ge 1$, and $t in mathbb{R}$, $W_j(S, K) le t$ iff there exists nonempty $T subseteq iota$ with $|T| le j$ such that $K subseteq igcup_{h in T} { x in X : e_h(x) le t }$.
- `W_inf_eq_zero_and_W_one_pos_iff`: in a metric space $X$, for finite nonempty $iota$, compact nonempty $K$, and all $S_h$ nonempty, $(W_infty(S, K) = 0 land W_1(S, K) > 0) iff (K subseteq overline{igcup_h S_h} land orall h,, K 
otsubseteq overline{S_h})$.
- `private_target_characterization`: for finite $iota$ with $K subseteq igcup_{h'} overline{S_{h'}}$, $h$ is indispensable ($K 
otsubseteq igcup_{h' 
eq h} overline{S_{h'}}$) iff there exists $x in K cap overline{S_h}$ avoiding all $overline{S_{h'}}$ ($h' 
eq h$) and possessing an open neighborhood $U 
i x$ with $(K cap U) cap overline{S_{h'}} = emptyset$ for all $h' 
eq h$.
- `W_eq_of_mutual_domination`: two nonempty families $S_1, S_2$ of nonempty sets whose closures mutually dominate each other ($orall h_1,exists h_2, overline{S_{1, h_1}} subseteq overline{S_{2, h_2}}$ and vice versa) have identical $W_j$ (for all $j ge 1$) and $W_infty$ on every compact nonempty $K$.
- `exists_maximal_closedAttainable`: for finite $iota$, every $overline{S_h}$ is contained in an inclusion-maximal $overline{S_{h'}}$.

### 3.3 `OpenLocus.lean` & `Components.lean`
- `isOpenMap_restrictToTarget_robustLocus` & `subset_robustLocus_of_isOpen_isOpenMap`: $f|_{R_f} : R_f 	o overline{f(P)}$ is an open map, and $R_f$ is the largest open subset $U subseteq P$ with this property.
- `theorem1_component_isOpen_isPathConnected`: in a locally path-connected space $P$, every connected component $C_c$ of $R_f$ is open in $P$ and path-connected.
- `theorem1_closed_outputs_cover`: if $pi_0(R_f)$ is finite and $overline{f(R_f)} = overline{f(P)}$, then $igcup_{c in pi_0(R_f)} overline{f(C_c)} = overline{f(P)}$.
- `theorem1_maximal_strategies`: for continuous $f : P 	o X$, compact nonempty $K$, nonempty $pi_0(R_f)$, $overline{f(R_f)} = overline{f(P)}$, and any nonempty family $A : iota 	o mathcal{P}(P)$ of nonempty sets each confined to $overline{C_c}$ for some $c in pi_0(R_f)$, we have $W_j({f(C_c)}, K) le W_j({f(A_h)}, K)$ for all $j ge 1$; and if $overline{igcup_h f(A_h)} = overline{f(P)}$, then $W_infty$ coincides and $W_j - W_infty$ for ${f(C_c)}$ is $le$ that for ${f(A_h)}$ for all $j ge 1$.

### 3.4 `Presentation.lean`
For continuous, open, surjective $q : P' 	o P$ and any $f : P 	o X$:
- `theorem2_openLocus_comp`: $O_{f circ q} = q^{-1}(O_f)$.
- `theorem2_robustLocus_comp`: $R_{f circ q} = q^{-1}(R_f)$.
- `theorem2_component_maps_into`: every component $C'_{c'}$ of $R_{f circ q}$ maps under $q$ into a unique component $C_c$ of $R_f$.
- `theorem2_errors`: on compact nonempty $K$ (with $R_f, R_{f circ q}$ nonempty), $W_j(f) le W_j(f circ q)$ for all $j ge 1$ and $W_infty(f circ q) = W_infty(f)$; moreover, if every component $C'_{c'}$ surjects under $q$ onto some component $C_c$, then the collections of closed component images coincide and $W_j(f circ q) = W_j(f)$ for all $j ge 1$.
- `component_surj_of_connected_fibers`, `component_surj_of_isProperMap`, `component_surj_of_isProperMap_locallyConnected`, `component_surj_of_isCoveringMap`: sufficient topological conditions guaranteeing component surjectivity (connected fibers; proper map with open components or locally connected $P'$; surjective covering map with locally connected $P$).
- `open_surjective_counterexample`: for $U_1 = (-infty, 1/2)$, $U_2 = (-1/2, infty)$, $q : U_1 oplus U_2 	o mathbb{R}$, $q$ is continuous, open, and surjective, while $W_1({mathbb{R}}, {-1, 1}) = 0$ and $W_1({U_1, U_2}, {-1, 1}) = 1/2$.

### 3.5 `NormRobustness.lean`
Let $X$ be a finite-dimensional nontrivial real normed space (or real vector space in `comparable_norms_error_le`).
- `RealNorm.equiv_ambient`: every `RealNorm X` is bi-Lipschitz equivalent to the ambient norm ($c|x| le N(x) le C|x|$ with $0 < c, C$).
- `comparable_norms_error_le`: for nonempty cones $B_h subseteq X$ ($t ge 0 implies t B_h subseteq B_h$) and norms $N_1, N_2$ satisfying $c N_1 le N_2 le C N_1$ ($0 < c, C$), $W_j(N_2) le (C/c) W_j(N_1)$ for all $j ge 1$ and $W_infty(N_2) le (C/c) W_infty(N_1)$.
- `theorem3_norm_robust_strict_advantage`: for a finite nonempty family of closed cones $B_h subseteq X$ containing $0$ (not assumed symmetric) and $j ge 1$:
  $$(orall N in operatorname{RealNorm}(X),, W_infty(N, B) < W_j(N, B)) iff left(igcup_{h in iota} B_h = X ;land; orall T subseteq iota,, 1 le |T| le j implies igcup_{h in T} B_h 
eq Xight).$$
  Note: since $X$ is nontrivial, $X 
eq emptyset$, so the condition for $T = emptyset$ holds automatically and `T.Nonempty` does not weaken the RHS.
- `boundary_smooth_norm_iff_span`: for a finite nonempty family of symmetric cones $B_h subseteq X$ containing $0$ and a norm on $X$ that is Fréchet differentiable on $X setminus {0}$, $W_infty(B, S_X) < 1 iff operatorname{span}_{mathbb{R}}(igcup_h B_h) = X$.
- `smooth_norm_strict_advantage_of_span`: under the same hypotheses plus $j ge 1$, if $operatorname{span}_{mathbb{R}}(igcup_h B_h) = X$ while no nonempty $T$ with $|T| le j$ has $operatorname{span}_{mathbb{R}}(igcup_{h in T} B_h) = X$, then $W_infty(B, S_X) < 1$ and $W_j(B, S_X) = 1$.

### 3.6 `Perturbation.lean`
- `W_perturbation_bound`, `W_inf_perturbation_bound`, `Gamma_perturbation_bound`: if compact nonempty $K_1, K_2$ are within bidirectional $delta$-distance and $S_1, S_2$ satisfy bidirectional $eta$-bounds on `strategyErr` over $K_2, K_1$, then $|W_j(S_1, K_1) - W_j(S_2, K_2)| le eta + delta$ ($j ge 1$), and (assuming all $S_{1,h}, S_{2,h}$ nonempty) $|W_infty(S_1, K_1) - W_infty(S_2, K_2)| le eta + delta$ and $|Gamma(S_1, K_1) - Gamma(S_2, K_2)| le 2(eta + delta)$.
- `infDist_eq_inter_closedBall_two`: in any seminormed additive commutative group $X$, if $0 in B$ and $|x| = 1$, then $operatorname{dist}(x, B) = operatorname{dist}(x, B cap overline{B}(0, 2))$.
- `cubic_zero_robustLocus`: for $f_0(t) = t^3$ on $mathbb{R}$, $O_{f_0} = R_{f_0} = mathbb{R}$.
- `cubic_perturbation_counterexample`: for $0 < a < 1$, $f(t) = t^3 - at$, $r = sqrt{a/3}$, $b = 2r^3$, $I_1 = (-infty, -r)$, $I_2 = (-r, r)$, $I_3 = (r, infty)$, $K = {-1, 1}$, $S = [f(I_1), f(I_2), f(I_3)]$, we have $O_f = R_f = mathbb{R} setminus {-r, r}$, $overline{f(I_1)} = (-infty, b]$, $overline{f(I_2)} = [-b, b]$, $overline{f(I_3)} = [-b, infty)$, $W_infty(S, K) = 0$, $W_1(S, K) = 1 - b$, and $Gamma(S, K) = 1 - b$.

---

## 4. Trap, Vacuity, and Soundness Audit

1. **Suspicious Tokens Scan** (comment-stripped across all 11 `.lean` files):
   - `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `partial`, `opaque`, `extern`, `sorryAx`, `lcProof`, `set_option`: **0 occurrences**.
2. **Vacuity & Empty-Domain Traps**:
   - `sInf ∅ = 0` in `W S K j`: guarded everywhere by `[Nonempty ι]` and `1 ≤ j` (or `j = 1`).
   - `sSup ∅ = 0` / unbounded `sSup = 0` in `menuErr` and `W_inf`: guarded everywhere by `IsCompact K` and `K.Nonempty`.
   - `Metric.infDist x ∅ = 0` in `strategyErr`: guarded by `∀ h, (S h).Nonempty` or `0 ∈ B h` in every theorem linking `strategyErr` to `W_inf` or set inclusion.
   - Typeclass consistency: no contradictory typeclass bundles; every theorem's hypotheses are jointly satisfiable by standard mathematical objects (e.g., $mathbb{R}^n$, compact nonempty $K$, finite nonempty index sets).
3. **Minor Non-Blocking Observations** (not soundness defects, noted for completeness):
   - **Obs 1 (`open_surjective_counterexample`, `Presentation.lean:468`)**: The Lean type signature proves `Continuous q ∧ IsOpenMap q ∧ Function.Surjective q` and computes `W` on `Unit → Set.univ` and `Bool → {U₁, U₂}`, without explicitly stating the type-level bridge that `Set.range (fun c' => (id ∘ q) '' componentSet (id ∘ q) c') = {U₁, U₂}`. Mathematically immediate, since $U_1 oplus U_2$ has exactly two connected components.
   - **Obs 2 (`cubic_perturbation_counterexample`, `Perturbation.lean:248`)**: Proves `openLocus f = {-r, r}ᶜ` and `robustLocus f = {-r, r}ᶜ` and computes errors on `I₁, I₂, I₃`, without explicitly asserting `Set.range (componentSet f) = {I₁, I₂, I₃}`. Again mathematically immediate on $mathbb{R} setminus {-r, r}$.
   - **Obs 3 (`W_le_iff_closed_nbhd_cover`, `FiniteCover.lean:48`)**: Does not assume `(S h).Nonempty`. Because Mathlib sets `Metric.infDist x ∅ = 0`, the equivalence is literally true as stated in terms of `strategyErr S h x ≤ t`; readers interpreting `{x | strategyErr S h x ≤ t}` as the closed $t$-neighborhood of $overline{S_h}$ should note that nonemptiness of $S_h$ is needed for that geometric reading (all downstream theorems enforce it).
   - **Obs 4 (`Audit/Axioms.lean`)**: Directly audits 39 declarations covering every major theorem; the only two `theorem` declarations not explicitly listed (`WithNorm.core` and `isOpen_componentSet`) are transitively verified via `theorem3_norm_robust_strict_advantage` and `component_surj_of_isProperMap_locallyConnected`.

---

## 5. Live `--trust=0` & `#print axioms` Verification

Executed in `/workspace/monograph-lean437/` with Lean 4.37.1:

- `lake env lean --trust=0 StructureCompetition.lean` → **exit code 0** (no output, no warnings, no errors).
- `lake env lean --trust=0 Audit/Statements.lean` → **exit code 0**.
- `lake env lean --trust=0 Audit/Axioms.lean` → **exit code 0**.

All **39** audited declarations in `Audit/Axioms.lean` depend **exclusively** on the three standard Lean axioms `[propext, Classical.choice, Quot.sound]`:

```text
'StructureCompetition.lipschitzWith_strategyErr' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructureCompetition.lipschitzWith_menuPointErr' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructureCompetition.exists_max_menuPointErr' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructureCompetition.exists_max_infDist_globalClosure' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructureCompetition.W_antitone' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructureCompetition.tendsto_W_atTop' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructureCompetition.nonattainment_example' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructureCompetition.arbitrary_split_example' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructureCompetition.exists_attaining_menu' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructureCompetition.W_le_iff_closed_nbhd_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructureCompetition.W_inf_eq_zero_and_W_one_pos_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructureCompetition.private_target_characterization' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructureCompetition.W_eq_of_mutual_domination' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructureCompetition.exists_maximal_closedAttainable' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructureCompetition.isOpenMap_restrictToTarget_robustLocus' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructureCompetition.subset_robustLocus_of_isOpen_isOpenMap' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructureCompetition.theorem1_component_isOpen_isPathConnected' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructureCompetition.theorem1_closed_outputs_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructureCompetition.theorem1_maximal_strategies' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructureCompetition.theorem2_openLocus_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructureCompetition.theorem2_robustLocus_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructureCompetition.theorem2_component_maps_into' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructureCompetition.theorem2_errors' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructureCompetition.component_surj_of_connected_fibers' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructureCompetition.component_surj_of_isProperMap' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructureCompetition.component_surj_of_isProperMap_locallyConnected' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructureCompetition.component_surj_of_isCoveringMap' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructureCompetition.open_surjective_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructureCompetition.RealNorm.equiv_ambient' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructureCompetition.comparable_norms_error_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructureCompetition.theorem3_norm_robust_strict_advantage' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructureCompetition.boundary_smooth_norm_iff_span' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructureCompetition.smooth_norm_strict_advantage_of_span' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructureCompetition.W_perturbation_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructureCompetition.W_inf_perturbation_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructureCompetition.Gamma_perturbation_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructureCompetition.infDist_eq_inter_closedBall_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructureCompetition.cubic_zero_robustLocus' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructureCompetition.cubic_perturbation_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## 6. Final Gate 4 Blind Review Verdict

**VERDICT: `PASS`**

All definitions and theorems across `Basic.lean`, `MenuError.lean`, `FiniteCover.lean`, `OpenLocus.lean`, `Components.lean`, `Presentation.lean`, `NormRobustness.lean`, and `Perturbation.lean` are mathematically faithful, free of vacuous or degenerate hypotheses, free of `sorry` / custom axioms / unsafe constructs, and pass Lean 4.37.1 `--trust=0` verification using only `[propext, Classical.choice, Quot.sound]`.

# Blind Review Report (Gate 4): `StructureCompetition.StableCore`

- **Verdict**: **PASS**
- **Review Date**: 2026-12-22 (UTC+8)
- **Lean Version**: Lean 4.37.1 (`6be762c4573d467cf3159beda61a8e74cc269a36`, Release)
- **Protocol Compliance**: Conducted strictly blind. No manuscript, markdown status file, referee report, or author prose was read. All `.lean` files were copied to `/tmp/blind-stablecore/` with all comments (`/-- ... -/`, `/- ... -/`, `-- ...`) mechanically stripped prior to inspection; every audit judgment below is derived purely from formal Lean types, definitions, and theorem statements, plus independent `lake env lean --trust=0` execution on the unmodified `/workspace/monograph-p1/` files.

---

## 1. Independent Kernel, Trust-0, Forbidden-Token, and Axiom Verification

Executed in `/workspace/monograph-p1/` (read-only) with `export PATH=$HOME/.elan/bin:$PATH`:

1. **Zero-trust kernel check (`lake env lean --trust=0`)**:
   - `StructureCompetition/StableCore/Glaeser.lean`: **EXIT 0**, 0 warnings
   - `StructureCompetition/StableCore/CoreEquivalence.lean`: **EXIT 0**, 0 warnings
   - `StructureCompetition/StableCore/SharpnessStepA.lean`: **EXIT 0**, 0 warnings
   - `StructureCompetition/StableCore/Sharpness.lean`: **EXIT 0**, 0 warnings
   - `StructureCompetition/StableCore.lean`: **EXIT 0**, 0 warnings
   - `Audit/AxiomsStableCore.lean`: **EXIT 0**, 0 warnings

2. **Forbidden-token scan** (across all 6 StableCore/Audit files and all 8 imported P0 files, comment-stripped):
   - Tokens checked: `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `native_decide`, `partial`, `extern`, `set_option.*false`.
   - **Total hits: 0**.

3. **Axiom audit (`Audit/AxiomsStableCore.lean`)**:
   - All **53** audited theorems print **exclusively** `[propext, Classical.choice, Quot.sound]` (no `Lean.ofReduceBool`, `Lean.trustCompiler`, `sorryAx`, or custom axioms).

---

## 2. Definitional Audit (Checking for Semantic & Coercion Traps)

| Symbol | Formal Definition | Assessment |
|---|---|---|
| `IsOpenAtOnInTarget f S p` / `glaeserStep f S` | `p ∈ S ∧ ∀ U ∈ nhdsWithin p S, f '' U ∈ nhdsWithin (f p) (closure (Set.range f))` | Exact topological definition of local openness of `f|_S : S → cl(range f)` at `p`. Proven equivalent to `S ⊆ glaeserStep f S ↔ IsOpenMap (restrictToTarget f S)` (`isOpenMap_restrictToTarget_iff_subset_glaeserStep`). |
| `glaeserIter f` | `0 ↦ Set.univ`, `i + 1 ↦ glaeserStep f (glaeserIter f i)` | Standard transfinite-initial finite Glaeser iteration. `glaeserIter f 1 = openLocus f`. |
| `stableCore f` | `⋃ (S : Set P) (_ : IsOpenMap (restrictToTarget f S)), S` | Largest subset on which `restrictToTarget f S` is an open map; proven equal to `OrderHom.gfp (glaeserStepHom f)` (`stableCore_eq_gfp`) and sandwiched as `robustLocus f ⊆ stableCore f ⊆ openLocus f`. |
| `mem_glaeserStep_iff_tendsto_infEDist` | Uses `Metric.infEDist p (S ∩ f ⁻¹' {y}) → 0` in `ENNReal` along `nhdsWithin (f p) (closure (Set.range f))` | **Avoids the `Metric.infDist p ∅ = 0` trap** because `Metric.infEDist p ∅ = ⊤`, so empty nearby fibers cannot falsely converge to `0`. |
| `W`, `W_inf`, `W_R`, `W_M` | `W S K j = sInf { menuErr S K T hT | T.Nonempty ∧ T.card ≤ j }` where `menuErr = sSup (menuPointErr '' K)` and `strategyErr S h x = Metric.infDist x (closure (S h))` | Every `ConnectedComponents` fiber (`componentSet`, `stableComponentSet`, `ConnectedComponents.mk ⁻¹' {c}`) is nonempty, so `closure (S h)` is always nonempty (no `infDist x ∅ = 0` trap). Every theorem on `W`/`W_R`/`W_M` explicitly requires `IsCompact K`, `K.Nonempty`, `1 ≤ j`, and `[Nonempty (ConnectedComponents ...)]` (or proves `0 < W ...`), preventing both `sSup ∅ = 0` and `sInf ∅ = 0` vacuities. |
| `IsProperMap` | Mathlib's `IsProperMap` (universally closed with compact fibers) | Matches the standard topological definition of a proper map. Verified for `properUniversalProj`, `deadzoneMap`, `stepAProj`, and `sharpProj` via closed subsets of products with compact spaces (`Set.Icc 0 1`, `AuxCube (n + 1)`, etc.). |
| `IsConnected` | Mathlib's `IsConnected` (`Nonempty ∧ IsPreconnected`) | Standard definition; nonemptiness is built in. |
| `Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1` | Standard Euclidean unit sphere $S^{d-1} subset mathbb{R}^d$ (for $d = 1$: ${-1, 1}$; for $d = n + 2 ge 2$: $S^{n+1}$) | Nonempty, compact, and carries the standard $ell^2$ Euclidean metric. |

**Result**: No definitional mismatches, topology errors (subtype vs. ambient), or `sInf ∅ = 0` / `infDist · ∅ = 0` / `ENat`/`EReal` coercion traps were found.

---

## 3. Vacuous-Hypothesis & Hidden-Contradiction Check

- **`Glaeser.lean`**:
  - `glaeserIter_stabilizes_of_dim_drop`: checked edge case `d = 0` — `h0` forces `glaeserBadImage f 0 = ∅`, giving immediate stabilization at step 0; for `d ≥ 1`, strict descent in `ℕ` from `dim B_0 < d` forces `B_d = ∅` and `stableCore f = glaeserIter f d`. Non-vacuous and sound.
  - `stableCore_closed_outputs_cover`: requires `[Finite (ConnectedComponents (stableCore f))]` and density of `f '' stableCore f` in `closure (Set.range f)`, which are standard and satisfiable.
- **`CoreEquivalence.lean`**:
  - `theorem1_simultaneous_minimum` & `theorem1_strict_advantage_iff`: The universal presentation `universalSpace f : Set (P × ℝ)` lives in the same universe `Type u` as `P : Type u`, and `nonempty_robust_universal_of_nonempty_stableCore` guarantees `Nonempty (ConnectedComponents (robustLocus (f ∘ universalProj f)))` whenever `Nonempty (ConnectedComponents (stableCore f))`. Thus the universal quantifier over `(Q : Type u, q : Q → P)` is **strictly non-vacuous** (inhabited by `universalProj f`). Moreover, the standalone lower bounds `W_M_le_W_R_comp` and `W_M_le_W_M_comp` are fully universe-polymorphic (`Q : Type w`).
  - `coarsening_id_single_strategy`: `[ConnectedSpace L]` implies `Nonempty L`, `stableCore id = Set.univ`, so `Nonempty (ConnectedComponents (stableCore id))` holds and `W_M id K 1 = 0` is genuine.
  - `deadzoneMap_strict_gap`: proves `W_inf_R deadzoneMap {-1, 1} = 0 ∧ W_R deadzoneMap {-1, 1} 1 = 1`; since `W_R = 1 > 0`, nonemptiness of `ConnectedComponents (robustLocus deadzoneMap)` is automatically witnessed.
- **`SharpnessStepA.lean` & `Sharpness.lean`**:
  - `theorem2_sharpness_coverage_dim1`: proves `0 < W_M (stepAProj 0) S 1` and `0 < W_R (stepAProj 0) S 1` before asserting `W_M ... S 2 = 0` and `W_R ... S 2 = 0`, so neither index type can be empty (since `sInf ∅ = 0` would contradict `0 < W ...`).
  - `theorem2_sharpness_coverage`: for all `n : ℕ` and `r ≥ 2`, proves `0 < W (...) S k ∧ 0 < W_M (sharpProj n r) S k ∧ 0 < W_R (sharpProj n r) S k` for all `1 ≤ k < r` (in particular for `k = 1`, since `2 ≤ r`), which strictly rules out empty component sets or vacuous `sInf ∅ = 0` at `k = r`.

---

## 4. Plain-Math Reconstruction & Theorem Strength Assessment

### A. `Glaeser.lean`
- **Glaeser refinement & stable core**: Defines the one-step local openness operator `glaeserStep f S` on subsets $S subseteq P$ relative to $overline{f(P)}$, its finite iterates $P_i = mathrm{glaeserIter}(f, i)$ starting from $P_0 = P$ with $P_1 = mathrm{openLocus}(f)$, and the stable core $M(f) = mathrm{stableCore}(f)$ as the union of all $S subseteq P$ on which $f|_S : S 	o overline{f(P)}$ is an open map.
- Proves $M(f)$ is itself open onto $overline{f(P)}$, equals the greatest fixed point $mathrm{gfp}(mathrm{glaeserStep}(f))$, satisfies $mathrm{robustLocus}(f) subseteq M(f) subseteq mathrm{openLocus}(f)$, and equals $P_d$ whenever $P_{d+1} = P_d$.
- **Metric fiber characterization**: For a pseudometric domain $P$, $p in mathrm{glaeserStep}(f, S) iff p in S$ and $mathrm{infEDist}(p, S cap f^{-1}(y)) 	o 0$ as $y 	o f(p)$ within $overline{f(P)}$.
- **Bad-image closure & abstract stabilization**: For $B_i = f(P_i setminus P_{i+1})$, proves $B_{i+1} subseteq overline{B_i}$, $B_i = emptyset implies (orall n ge i, B_n = emptyset) land M(f) = P_i$, and if any $mathbb{N}$-valued dimension function satisfies $dim(B_0) < d$ (when $B_0 
eq emptyset$) and $dim(B_{i+1}) < dim(B_i)$ (when both nonempty), then $P_{d+1} = P_d = M(f)$.
- **Component cover**: If $M(f)$ has finitely many connected components and $overline{f(M(f))} = overline{f(P)}$, the closures of component images cover $overline{f(P)}$.

### B. `CoreEquivalence.lean`
- **Presentation lower bounds**: For any continuous surjection $q : Q 	o P$, $q(M(f circ q)) subseteq M(f)$ and $q(R(f circ q)) subseteq M(f)$, each connected component maps into a unique connected component of $M(f)$, and hence $W_M(f, K, j) le W_R(f circ q, K, j)$ and $W_M(f, K, j) le W_M(f circ q, K, j)$ for all compact nonempty $K subseteq X$ and $j ge 1$.
- **Universal presentation & Theorem 1 (`theorem1_simultaneous_minimum`, `theorem1_strict_advantage_iff`)**: Constructs $Q^* = (P 	imes {0}) cup (M(f) 	imes (0, 1]) subseteq P 	imes mathbb{R}$ with projection $q^* : Q^* 	o P$, which is a continuous surjection with connected fibers and a continuous global section $p mapsto (p, 0)$, and attains $W_R(f circ q^*, K, j) = W_M(f circ q^*, K, j) = W_M(f, K, j)$ and $W_{infty, R}(f circ q^*, K) = W_{infty, M}(f circ q^*, K) = W_{infty, M}(f, K)$ simultaneously for all compact nonempty $K$ and all $j ge 1$. Consequently, strict advantage $W_{infty, M}(f, K) < W_R(f circ q, K, j)$ holds for every continuous surjection $q$ if and only if $W_{infty, M}(f, K) < W_M(f, K, j)$.
- **Proper realization (`isProperMap_properUniversalProj`, `properUniversal_attains_of_isLocallyClosed`)**: When $M(f)$ is locally closed in $P$, the closed subspace ${(p, t) in P 	imes [0, 1] : t = 0 lor p in overline{M(f)}}$ yields a **proper** continuous surjection attaining $W_R(f circ q_{mathrm{prop}}, K, j) = W_M(f, K, j)$ for all $j ge 1$.
- **Open-surjection commutation**: For any continuous open surjection $q : Q 	o P$, `glaeserStep`, `glaeserIter`, and `stableCore` commute with $q^{-1}$; if fibers are also connected, $W_M(f circ q, K, j) = W_M(f, K, j)$.
- **Counterexamples**: `id : L → L` on a connected pseudometric space has $M(mathrm{id}) = L$ and $W_M(mathrm{id}, K, 1) = 0$; the continuous proper connected-fiber surjection `deadzoneMap : ℝ → ℝ` has $O = R = M = (-infty, -1) cup (1, infty)$ and strict gap $W_{infty, R} = 0 < 1 = W_R(cdot, {-1, 1}, 1)$.

### C. `SharpnessStepA.lean`
- Constructs recursively for every $n in mathbb{N}$ a closed subset `stepASet n` $subseteq mathbb{R}^{n+1} 	imes [-1, 1]^{n+1}$ with proper surjective coordinate projection `stepAProj n : stepASet n → ℝ^{n+1}` and marked point `stepAMark n = (0, 0)`.
- Proves the exact recursive Glaeser characterization (`stepA_glaeserIter_succ_iff`), exact removal of `stepAMark n` at step $n + 1$ (`stepAMark_exact_removal`: survives step $n$, removed at step $n + 1$), and stabilization at step $n + 1$ (`stepA_stabilizes`: $P_{n+2} = P_{n+1}$).
- **Dimension-1 sharpness (`theorem2_sharpness_coverage_dim1`)**: For $d = 1$ (`stepASet 0`, `stepAProj 0 : stepASet 0 → ℝ^1`), proves closedness, connectedness, properness, surjectivity, and on $S^0 = {-1, 1}$: $0 < W_M(cdot, S^0, 1)$, $W_M(cdot, S^0, 2) = 0$, $0 < W_R(cdot, S^0, 1)$, $W_R(cdot, S^0, 2) = 0$.

### D. `Sharpness.lean`
- **Theorem 2 (`theorem2_sharpness_coverage`)**: For every dimension $d = n + 2 ge 2$ and every $r ge 2$, constructs a closed, connected subspace `sharpSpace n r` $subseteq mathbb{R}^d 	imes [-1, 1]^d 	imes mathbb{R}^r$ (gluing $r$ sector-restricted copies of `stepASet (n + 1)` at `sharpMark n r`) with a **proper, surjective** projection `sharpProj n r : sharpSpace n r → ℝ^d` such that:
  1. For every $j < d$ ($j = 0, dots, d - 1$), a **single** connected component of the $j$-th Glaeser iterate has image closure covering the entire unit sphere $S^{d-1} subset mathbb{R}^d$ (because `sharpMark n r` survives through step $d - 1$ and lies in the closure of all $r$ open sector sheets).
  2. At step $j = d$ (`sharpMark n r` is removed at step $d$ by `sharpMark_exact_removal`), for every $1 le k < r$, the $k$-strategy minimax error on $S^{d-1}$ is **strictly positive** for all three loci: the $d$-th Glaeser iterate, the stable core ($W_M$), and the robust locus ($W_R$).
  3. At $k = r$, all three minimax errors equal $0$.

**Strength Assessment**: Every theorem statement is genuinely strong, faithful to standard mathematical topology/analysis, and hides no unproven claims inside structures, typeclasses, or weakened quantifiers.

---

## 5. Final Verdict

**PASS** — Zero blocking issues, zero definitional traps, zero vacuous hypotheses, zero forbidden tokens, clean `--trust=0` kernel verification across all files, and standard three-axiom dependency across all 53 audited theorems.

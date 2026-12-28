module
public import RollingFourier.EndToEndHelpers
public import RollingFourier.ProbBudget
public import RollingFourier.ChargeWiring
public import RollingFourier.Main

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset MeasureTheory OriginalOuter OriginalIndex WeightedSinc DiscreteFourier ActivationBudget ActivationPartition CutRanks Variations Specialization ProjectiveSections LocalFlags
open scoped NNReal
noncomputable section

/-- Universal absolute exponent-budget constant `canonCExp : ℝ` (`0` parameters; completely independent
of all route, scale, source, and dimension inputs). -/
def canonCExp : ℝ :=
  (absCExp 102400 386 / (16 * Real.log 2) + 6 * (2 : ℝ) ^ 74) / Real.log 2

lemma canonCExp_pos : 0 < canonCExp := by
  unfold canonCExp
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : 0 < absCExp 102400 386 := absCExp_pos 102400 386 (by norm_num)
  positivity

/-- Trivial 1-point Dirac law at `0 : ℤ`, used as the placeholder `ζ` on non-pre-merge levels. -/
def trivialZeroLaw : Law where
  A := Unit
  inst := inferInstance
  w := fun _ => 1
  x := fun _ => 0
  nonneg := fun _ => by norm_num
  total := by simp

lemma trivialZeroLaw_atom_le_one (z : ℤ) :
    OriginalOuter.atom trivialZeroLaw.w trivialZeroLaw.x z ≤ 1 := by
  unfold OriginalOuter.atom trivialZeroLaw
  by_cases hz : (0 : ℤ) = z
  · simp [hz]
  · simp [hz]

/-- Canonical preceding-pool size `W_{j-1}` (`ROLLING-POOLS.md` §2):
- `j ≤ 1`: `W_0 = L_p * K / 2`
- `2 ≤ j ≤ d_p`: `W_{j-1} = poolSize K L_p (j - 1)`
- `j = d_p + 1` (merge at `p ≥ 2`): `min (poolSize K L_p d_p) (poolSize K L_{p-1} j_prev)`. -/
def canonWold (K_real : ℝ) (L : ℕ → ℝ) (d : ℕ → ℕ) (p j : ℕ) : ℝ :=
  if j ≤ 1 then L p * K_real / 2
  else if j ≤ d p then (poolSize K_real (L p) (j - 1) : ℝ)
  else if p ≤ 1 then (poolSize K_real (L 1) (d 1) : ℝ)
  else min (poolSize K_real (L p) (d p) : ℝ)
    (poolSize K_real (L (p - 1)) (if p = 2 then d 1 else d (p - 1) + 1) : ℝ)

/-- Deterministic prior-law atom cap `D_old` for the §4 merge cross-convolution check at prep `p ≥ 2`. -/
def canonDold (K_real : ℝ) (L : ℕ → ℝ) (d : ℕ → ℕ) (p : ℕ) : ℝ :=
  if p ≤ 1 then
    (canonBMult (2 * poolSize K_real (L 1) (d 1)) : ℝ) / (poolSize K_real (L 1) (d 1) : ℝ)
  else
    let j_prev := if p = 2 then d 1 else d (p - 1) + 1
    let q_prev := poolSize K_real (L (p - 1)) j_prev
    (canonBMult (2 * q_prev) : ℝ) / (q_prev : ℝ)

lemma canonDold_pos (K_real : ℝ) (L : ℕ → ℝ) (d : ℕ → ℕ) (p : ℕ)
    (hp1 : 1 ≤ p) (hK : 1 ≤ K_real) (hL_pos : ∀ i ∈ Icc 1 p, 0 < L i) :
    0 < canonDold K_real L d p := by
  unfold canonDold
  by_cases hp : p ≤ 1
  · simp only [hp, ↓reduceIte]
    have h1 : 0 < L 1 := hL_pos 1 (mem_Icc.2 ⟨le_rfl, hp1⟩)
    have hq : 0 < poolSize K_real (L 1) (d 1) := by
      unfold poolSize; exact Nat.ceil_pos.2 (by positivity)
    have hb : 0 < canonBMult (2 * poolSize K_real (L 1) (d 1)) := canonBMult_pos _
    positivity
  · simp only [hp, ↓reduceIte]
    have hprev : 0 < L (p - 1) := hL_pos (p - 1) (mem_Icc.2 ⟨by omega, by omega⟩)
    have hq : 0 < poolSize K_real (L (p - 1)) (if p = 2 then d 1 else d (p - 1) + 1) := by
      unfold poolSize; exact Nat.ceil_pos.2 (by positivity)
    have hb : 0 < canonBMult (2 * poolSize K_real (L (p - 1)) (if p = 2 then d 1 else d (p - 1) + 1)) :=
      canonBMult_pos _
    positivity

/-- Cumulative gate length of the first `j` sum levels of preparation `p`. -/
def winSumCut {K : Type} [Field K] [CharZero K] {P : Route K} {n : ℕ}
    (sumWin : ℕ → ℕ → GateWindow P n) (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => winSumCut sumWin p j + ((sumWin p j).cut + (sumWin p j).warm)

/-- Cumulative gate length across the first `k` preparations (`1 ≤ k`). -/
def winPrepCut {K : Type} [Field K] [CharZero K] {P : Route K} {n : ℕ}
    (sumWin : ℕ → ℕ → GateWindow P n) (mergeWin : ℕ → GateWindow P n) (d : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => winSumCut sumWin 1 (d 1)
  | k + 2 =>
      winPrepCut sumWin mergeWin d (k + 1) +
        winSumCut sumWin (k + 2) (d (k + 2)) +
        ((mergeWin (k + 2)).cut + (mergeWin (k + 2)).warm)

/-- Cumulative pivot-doubling exponent across the first `k` preparations. -/
def prepScaleExp (d : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => d 1
  | k + 2 => prepScaleExp d (k + 1) + d (k + 2) + 1

/-- Starting route index of sum level `j` (`0`-indexed: `0 ≤ j < d p`) in preparation `p` (`1 ≤ p`). -/
def sumStartPos {K : Type} [Field K] [CharZero K] {P : Route K} {n : ℕ}
    (pos₀ : ℕ) (sumWin : ℕ → ℕ → GateWindow P n) (mergeWin : ℕ → GateWindow P n)
    (d : ℕ → ℕ) (p j : ℕ) : ℕ :=
  pos₀ + (if p ≤ 1 then 0 else winPrepCut sumWin mergeWin d (p - 1)) + winSumCut sumWin p j

/-- Starting route index of the merge level (`j = d p + 1`) in preparation `p` (`2 ≤ p`). -/
def mergeStartPos {K : Type} [Field K] [CharZero K] {P : Route K} {n : ℕ}
    (pos₀ : ℕ) (sumWin : ℕ → ℕ → GateWindow P n) (mergeWin : ℕ → GateWindow P n)
    (d : ℕ → ℕ) (p : ℕ) : ℕ :=
  pos₀ + winPrepCut sumWin mergeWin d (p - 1) + winSumCut sumWin p (d p)

lemma SumTrace.taggedRows_map_sum {p q : Law} {d : ℕ} (s : SumTrace p d q) (h : ℕ) (f : ℕ → ℝ) :
    ((s.taggedRows h).map (fun z => f z.1)).sum = ∑ j ∈ Icc 1 d, f j := by
  induction s generalizing h with
  | zero => simp [SumTrace.taggedRows]
  | @next k _ _prev _step ih =>
    simp only [SumTrace.taggedRows, List.map_cons, List.sum_cons, ih (2 * h)]
    have hmem : k + 1 ∉ Icc 1 k := by simp
    have hIcc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, sum_insert hmem]

lemma PreparationTrace.taggedRows_map_sum {P : ℕ → Law} {d : ℕ → ℕ} {g : ℕ} {p : Law}
    (s : PreparationTrace P d g p) (h : ℕ) (F : ℕ → ℕ → ℝ) :
    ((s.taggedRows h).map (fun tr => F tr.prep tr.level)).sum =
      ∑ i ∈ Icc 1 g, ((∑ j ∈ Icc 1 (d i), F i j) + if 2 ≤ i then F i (d i + 1) else 0) := by
  induction s with
  | first cur =>
    simp only [PreparationTrace.taggedRows, List.map_map, Function.comp_def]
    rw [cur.taggedRows_map_sum h (F 1)]
    simp
  | @next k _ _ prev now _merge ih =>
    simp only [PreparationTrace.taggedRows, List.map_cons, List.sum_cons, List.map_append,
      List.sum_append, List.map_map, Function.comp_def]
    rw [now.taggedRows_map_sum h (F (k + 1)), ih]
    have hmem : k + 1 ∉ Icc 1 k := by simp
    have hIcc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, sum_insert hmem]
    have h2 : 2 ≤ k + 1 := by have := prev.pos; omega
    simp only [h2, ↓reduceIte]
    ring

lemma PreparationTrace.prep_one_level_le {P : ℕ → Law} {d : ℕ → ℕ} {k : ℕ} {q : Law}
    (tr : PreparationTrace P d k q) (h : ℕ) (r : TaggedRow)
    (hr : r ∈ tr.taggedRows h) (hr1 : r.prep = 1) : r.level ≤ d 1 := by
  induction tr with
  | first cur =>
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hr
    exact (cur.tagged_exponent h z.1 z.2 hz).2.1
  | @next _k' _ _ prev _now _merge ih =>
    simp only [PreparationTrace.taggedRows, List.mem_cons, List.mem_append, List.mem_map] at hr
    rcases hr with rfl | ⟨z, _, rfl⟩ | hprev
    · have := prev.pos; simp at hr1; omega
    · have := prev.pos; simp at hr1; omega
    · exact ih hprev

set_option maxHeartbeats 800000 in
/-- Single canonical rolling-pools window (adaptive sampling segment `win.cut` followed by
ordinary warm-up doubling block `win.warm`), constructing ALL internal probability and empirical
parameters internally and discharging the 9-term union bound `< 1` unconditionally. -/
theorem canonical_step {K : Type} [Field K] [CharZero K]
    {P : Route K} {n bound pos D M M_max j : ℕ} (valid : P.Valid bound n) (s : Reach P pos)
    (win : GateWindow P n)
    (p_law q_law ζ_law : Law)
    (xp : p_law.A → ℕ) (yq : q_law.A → ℕ) (zζ : ζ_law.A → ℕ)
    (hxp_eq : ∀ a, p_law.x a = (xp a : ℤ))
    (hyq_eq : ∀ b, q_law.x b = (yq b : ℤ))
    (hzζ_eq : ∀ c, ζ_law.x c = (zζ c : ℤ))
    (L_p K_real n_real Wold s₀_step D_old δ_merge : ℝ) (B : ℝ≥0)
    (hcut_warm : pos + (win.cut + win.warm) ≤ n)
    (hj : 1 ≤ j) (hj_ub : (j : ℝ) ≤ 3 * (Real.log L_p / Real.log 2) + 1)
    (hK : 1 ≤ K_real) (hL : (2 : ℝ) ^ 20 ≤ L_p) (hn : 256 ≤ n_real)
    (hKL2 : L_p ^ 2 ≤ K_real)
    (hB_pos : 0 < (B : ℝ)) (hB_le : (B : ℝ) ≤ 128 * K_real)
    (hWold_ge : (2 : ℝ) ^ 28 * K_real ≤ Wold)
    (hq_ge : (2 : ℝ) ^ 28 * K_real ≤ (poolSize K_real L_p j : ℝ))
    (hs0_nn : 0 ≤ s₀_step) (hs0_le : s₀_step ≤ 2 * (K_real / L_p ^ 2))
    (h2M_max : 2 * M ≤ M_max)
    (hM : D ≤ (s.val.filter fun a => M ≤ a).card)
    (hxp : ∀ a, xp a ∈ s.val ∧ 0 < xp a ∧ xp a ≤ M)
    (hyq : ∀ b, yq b ∈ s.val ∧ 0 < yq b ∧ yq b ≤ M)
    (hzζ : ∀ c, zζ c ≤ M_max)
    (hcost : ∀ i, pos + win.gate i < n → P.loss ⊤ (pos + win.gate i) < D)
    (hfee : ∀ i, pos + win.gate i < n → (P.loss ⊤ (pos + win.gate i) : ℝ) ≤ B)
    (hwarm : ∃ G_w : Finset ℕ,
      (∀ i < win.warm, i ∈ G_w → P.loss ⊤ (pos + win.cut + i) < D) ∧
      D ≤ ((range win.warm).filter fun i => i ∈ G_w).card)
    (hsmall₁ : ∀ U : Finset ℤ, U.card < D → setMass p_law.w p_law.x U ≤ 16 * ((U.card : ℝ) + s₀_step) / Wold)
    (hsmall₂ : ∀ U : Finset ℤ, U.card < D → setMass q_law.w q_law.x U ≤ 16 * ((U.card : ℝ) + s₀_step) / Wold)
    (hcap_in : ∀ z : ℤ, OriginalOuter.atom (p_law.combine q_law).w (p_law.combine q_law).x z ≤
      2 * (1.01 : ℝ) ^ (j - 1) / (L_p * K_real))
    (hD_old_pos : 0 < D_old) (hδ_merge : 0 ≤ δ_merge)
    (hD_old : ∀ z : ℤ, OriginalOuter.atom ζ_law.w ζ_law.x z ≤ D_old)
    (h4qN : 4 * poolSize K_real L_p j ≤ win.N)
    (hN_theta : (1 / 1600 : ℝ) * thetaLevel K_real L_p Wold j * L_p * K_real / (j : ℝ) ^ 2 ≤ (win.N : ℝ))
    (hN_err : (2 : ℝ) ^ 16 * L_p ^ 4 ≤ (win.N : ℝ))
    (hN_ub : 32 * L_p ^ 4 * (win.N : ℝ) ≤ (poolSize K_real L_p j : ℝ) ^ 2)
    (hT5 : Real.log (80 * (poolSize K_real L_p j : ℝ) / n_real ^ (-12 : ℝ) + 1) ≤
      (poolSize K_real L_p j : ℝ) * (n_real ^ (-9 / 20 : ℝ)) ^ 2 / 8)
    (hT6 : Real.log (20 * (poolSize K_real L_p j : ℝ) * ((Icc 0 (4 * (M_max : ℤ))).card : ℝ) + 1) ≤
      (1e-3 : ℝ) ^ 2 * (poolSize K_real L_p j : ℝ) ^ 3 /
        (2 * L_p ^ 2 * K_real ^ 2 * (canonBMult (2 * poolSize K_real L_p j) : ℝ) ^ 2))
    (hT7 : Real.log (20 * (poolSize K_real L_p j : ℝ) * ((Icc 0 (4 * (M_max : ℤ))).card : ℝ) + 1) ≤
      (poolSize K_real L_p j : ℝ) * δ_merge ^ 2 / (2 * D_old ^ 2)) :
    ∃ (act_win : ℕ → Option (ℕ × ℕ)) (r : RetainedLevel (p_law.combine q_law))
      (posSet : Finset ℕ) (R_ord : ℝ),
      let s_next := replayPrefix valid s act_win (win.cut + win.warm) hcut_warm
      let quota := poolSize K_real L_p j
      s.val ⊆ s_next.val ∧
      D ≤ (s_next.val.filter fun a => 2 * M ≤ a).card ∧
      (r.S.card = quota ∧ r.T ≤ 2 * quota ∧ r.eps ≤ 1e-4) ∧
      (0 ≤ R_ord ∧
        R_ord ≤ ∑ k ∈ (range (win.cut + win.warm)).filter (fun k => act_win k = none),
          routeOrdinaryLoss valid s act_win k) ∧
      (posSet.card = quota ∧
        (∀ u ∈ posSet, ∃ i < win.N, u = pos + win.gate i) ∧
        (∀ k < win.cut + win.warm, (act_win k).isSome = true ↔ pos + k ∈ posSet)) ∧
      (∃ x_out : r.out.A → ℕ,
        (∀ a, r.out.x a = (x_out a : ℤ)) ∧
        (∀ a, x_out a ∈ s_next.val ∧ 0 < x_out a ∧ x_out a ≤ 2 * M)) ∧
      (∀ b, canonB0 K_real L_p ≤ b → b ≤ max (canonB0 K_real L_p) (max D ⌈128 * K_real⌉₊) →
        ¬ ∃ J : Finset (Fin r.T), J.card = 16 * b ∧ (J.image r.sample).card ≤ b) ∧
      (∀ U : Finset ℤ, U.card < D →
        setMass r.out.w r.out.x U ≤ 16 * ((U.card : ℝ) + (canonB0 K_real L_p : ℝ)) / (quota : ℝ)) ∧
      (∀ z : ℤ, OriginalOuter.atom r.out.w r.out.x z ≤ (canonBMult (2 * quota) : ℝ) / (quota : ℝ)) ∧
      (∀ z : ℤ, OriginalOuter.atom (prodWeight (prefixWeight : Fin r.T → ℝ) prefixWeight)
        (fun ab => r.sample ab.1 + r.sample ab.2) z ≤ canonCap K_real L_p j) ∧
      (∀ z : ℤ, OriginalOuter.atom (r.out.combine r.out).w (r.out.combine r.out).x z ≤
        2 * (1.01 : ℝ) ^ j / (L_p * K_real)) ∧
      (∀ z : ℤ, OriginalOuter.atom (r.out.combine ζ_law).w (r.out.combine ζ_law).x z ≤
        (1 + (1e-4 : ℝ)) * (2 * (1.01 : ℝ) ^ (j - 1) / (L_p * K_real) + δ_merge)) ∧
      (∀ h : ℕ, 96 ≤ 2 * h →
        (r.row h).rel = n_real ^ (-1 / 5 : ℝ) ∧
        (r.row h).err ≤ 2 * n_real ^ (-12 : ℝ) ∧
        (r.row h).eps ≤
          102400 * ((j : ℝ) ^ 2 * K_real / (thetaLevel K_real L_p Wold j * L_p * Wold)) *
            (R_ord / K_real ^ 2) +
          386 * (1 / L_p ^ 2 + n_real ^ (-1 / 10 : ℝ))) := by
  have hLp : 0 < L_p := (by positivity : (0 : ℝ) < (2 : ℝ) ^ 20).trans_le hL
  have hL1 : 1 ≤ L_p := (by norm_num : (1 : ℝ) ≤ (2 : ℝ) ^ 20).trans hL
  have hKp : 0 < K_real := by linarith
  have hWold_pos : 0 < Wold := by linarith
  let quota := poolSize K_real L_p j
  have hquota_pos : 0 < quota := by
    exact_mod_cast (show (0 : ℝ) < (quota : ℝ) by dsimp only [quota]; linarith)
  have hquota_ge1 : 1 ≤ quota := hquota_pos
  have hNp_R : (0 : ℝ) < (win.N : ℝ) := by exact_mod_cast win.hN
  let α : ℝ := 2 * (quota : ℝ) / (win.N : ℝ)
  let ε : ℝ := 1e-4
  let Δw : ℝ := Real.sqrt (6 * (win.N : ℝ)) * (B : ℝ)
  let Δr : ℝ := Real.sqrt (6 * (win.N : ℝ))
  let cap_in : ℝ := 2 * (1.01 : ℝ) ^ (j - 1) / (L_p * K_real)
  let b₀ : ℕ := canonB0 K_real L_p
  let bmax : ℕ := max b₀ (max D ⌈128 * K_real⌉₊)
  let b_mult : ℕ := canonBMult (2 * quota)
  let V : Finset ℤ := Icc 0 (4 * (M_max : ℤ))
  let δ : ℝ := n_real ^ (-9 / 20 : ℝ)
  let s_cut : ℝ := n_real ^ (-1 / 4 : ℝ)
  let η_freq : ℝ := n_real ^ (-12 : ℝ)
  let Δ_pair : ℕ → ℝ := fun T => (1e-3 : ℝ) * (T : ℝ) ^ 2 / (L_p * K_real)
  have hcut : pos + win.cut ≤ n := by omega
  have hα0 : 0 ≤ α := by dsimp only [α]; positivity
  have hα1 : α ≤ 1 / 2 := by
    dsimp only [α]
    rw [div_le_iff₀ hNp_R]
    have h4 : 4 * (quota : ℝ) ≤ (win.N : ℝ) := by exact_mod_cast h4qN
    linarith
  have hα_eq : α * (win.N : ℝ) = 2 * (quota : ℝ) := by
    dsimp only [α]; field_simp [hNp_R.ne']
  have hs0_2K : s₀_step ≤ 2 * K_real := by
    have : K_real / L_p ^ 2 ≤ K_real := div_le_self hKp.le (one_le_pow₀ hL1)
    linarith
  have hcrude : 16 * ((B : ℝ) + 2 * s₀_step) / Wold ≤ ε / 4 :=
    crude_of_Wold_ge K_real (B : ℝ) s₀_step Wold hK hB_le hs0_2K hWold_ge
  have hcap0 : 0 ≤ cap_in := by dsimp only [cap_in]; positivity
  have hcap_le_canon : cap_in ≤ canonCap K_real L_p j := by
    dsimp only [cap_in, canonCap]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith
  have hT34 := auto_prob_T3_T4 K_real L_p cap_in j hK hL hj hj_ub hcap0 hcap_le_canon
  have hL4_huge : (2.4e9 : ℝ) ≤ 32 * L_p ^ 4 := by
    have : ((2 : ℝ) ^ 20) ^ 4 ≤ L_p ^ 4 := pow_le_pow_left₀ (by positivity) hL 4
    nlinarith [show (2.4e9 : ℝ) ≤ 32 * ((2 : ℝ) ^ 20) ^ 4 by norm_num]
  have hT1 : 24 * (win.N : ℝ) ≤ (quota : ℝ) ^ 2 := by
    dsimp only [quota]; nlinarith
  have hT2 : 24 * (win.N : ℝ) ≤ (ε * (quota : ℝ)) ^ 2 := by
    dsimp only [ε, quota]
    have : (1e-4 * (poolSize K_real L_p j : ℝ)) ^ 2 = 1e-8 * (poolSize K_real L_p j : ℝ) ^ 2 := by ring
    rw [this]; nlinarith
  have hT6_all : ∀ T ∈ Icc quota (2 * quota),
      Real.log (20 * (quota : ℝ) * (V.card : ℝ) + 1) ≤ (Δ_pair T) ^ 2 / (2 * (T : ℝ) * (b_mult : ℝ) ^ 2) := by
    intro T hT
    have hqT : (quota : ℝ) ≤ (T : ℝ) := Nat.cast_le.2 (mem_Icc.1 hT).1
    have hTp : (0 : ℝ) < (T : ℝ) := by linarith
    have hbm_p : (0 : ℝ) < (b_mult : ℝ) := by exact_mod_cast canonBMult_pos (2 * quota)
    have hrew : (Δ_pair T) ^ 2 / (2 * (T : ℝ) * (b_mult : ℝ) ^ 2) =
        (1e-3 : ℝ) ^ 2 * (T : ℝ) ^ 3 / (2 * L_p ^ 2 * K_real ^ 2 * (b_mult : ℝ) ^ 2) := by
      dsimp only [Δ_pair]
      field_simp [hLp.ne', hKp.ne', hTp.ne', hbm_p.ne']
    rw [hrew]
    refine hT6.trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hqT 3) (by norm_num)
  have hT8 : 6 * (win.N : ℝ) * (B : ℝ) ^ 2 ≤ Δw ^ 2 := by
    dsimp only [Δw]; rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hT9 : 6 * (win.N : ℝ) ≤ Δr ^ 2 := by
    dsimp only [Δr]; rw [Real.sq_sqrt (by positivity)]
  have hprob :
      let M_pref := 2 * quota
      let η_emp :=
        (∑ c ∈ Icc b₀ bmax, (M_pref.choose (16 * c) : ℝ) * ((16 * c).choose c : ℝ) * ((c : ℝ) * cap_in) ^ (15 * c)) +
        (M_pref.choose (b_mult + 1) : ℝ) * cap_in ^ b_mult +
        (∑ T ∈ Icc quota (2 * quota), (4 * Real.exp (-(T : ℝ) * δ ^ 2 / 8)) / η_freq) +
        (∑ T ∈ Icc quota (2 * quota), (V.card : ℝ) * Real.exp (-(Δ_pair T) ^ 2 / (2 * (T : ℝ) * (b_mult : ℝ) ^ 2))) +
        (∑ T ∈ Icc quota (2 * quota), (V.card : ℝ) * Real.exp (-(T : ℝ) * δ_merge ^ 2 / (2 * D_old ^ 2)))
      Real.exp (-(quota : ℝ) ^ 2 / (8 * (win.N : ℝ))) +
      Real.exp (-(ε * (quota : ℝ) / 2) ^ 2 / (2 * (win.N : ℝ))) +
      (η_emp + (Real.exp (-Δw ^ 2 / (2 * (win.N : ℝ) * (B : ℝ) ^ 2)) +
        Real.exp (-Δr ^ 2 / (2 * (win.N : ℝ))))) < 1 := by
    dsimp only
    have hηp : 0 < η_freq := Real.rpow_pos_of_pos (by linarith) _
    have hcard_pref : ((Icc quota (2 * quota)).card : ℝ) ≤ 2 * (quota : ℝ) := by
      rw [Nat.card_Icc]; exact_mod_cast (show 2 * quota + 1 - quota ≤ 2 * quota by omega)
    have hp1 : Real.exp (-(quota : ℝ) ^ 2 / (8 * (win.N : ℝ))) ≤ 1 / 10 :=
      (Real.exp_le_exp.2 (by rw [div_le_iff₀ (by positivity)]; linarith)).trans exp_neg_three_le_tenth
    have hp2 : Real.exp (-(ε * (quota : ℝ) / 2) ^ 2 / (2 * (win.N : ℝ))) ≤ 1 / 10 := by
      refine (Real.exp_le_exp.2 ?_).trans exp_neg_three_le_tenth
      rw [div_le_iff₀ (by positivity)]
      have hq4 : (ε * (quota : ℝ) / 2) ^ 2 = (ε * (quota : ℝ)) ^ 2 / 4 := by ring
      have hT2' : 24 * (win.N : ℝ) ≤ (ε * (quota : ℝ)) ^ 2 := hT2
      nlinarith [hq4, hT2']
    have hp3 := occupancy_sum_le_tenth (2 * quota) b₀ bmax cap_in (canonB0_ge_one K_real L_p) hcap0 hT34.1
    have hp4 := multiplicity_le_tenth (2 * quota) b_mult cap_in hcap0 hT34.2
      (canonBMult_ge_ten (2 * quota)) (canonBMult_log (2 * quota))
    have hp5 : (∑ T ∈ Icc quota (2 * quota), (4 * Real.exp (-(T : ℝ) * δ ^ 2 / 8)) / η_freq) ≤ 1 / 10 := by
      have hterm : ∀ T ∈ Icc quota (2 * quota),
          (4 * Real.exp (-(T : ℝ) * δ ^ 2 / 8)) / η_freq ≤ 4 / (η_freq * (80 * (quota : ℝ) / η_freq + 1)) := by
        intro T hT
        have hqT : (quota : ℝ) ≤ (T : ℝ) := Nat.cast_le.2 (mem_Icc.1 hT).1
        have harg : -((T : ℝ) * δ ^ 2 / 8) ≤ -Real.log (80 * (quota : ℝ) / η_freq + 1) := by
          have : (quota : ℝ) * δ ^ 2 / 8 ≤ (T : ℝ) * δ ^ 2 / 8 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hqT (sq_nonneg δ)) (by norm_num)
          dsimp only [δ, η_freq] at this ⊢
          linarith [hT5]
        have hexp_le : Real.exp (-(T : ℝ) * δ ^ 2 / 8) ≤ 1 / (80 * (quota : ℝ) / η_freq + 1) := by
          calc
            Real.exp (-(T : ℝ) * δ ^ 2 / 8) = Real.exp (-((T : ℝ) * δ ^ 2 / 8)) := by congr 1; ring
            _ ≤ Real.exp (-Real.log (80 * (quota : ℝ) / η_freq + 1)) := Real.exp_le_exp.2 harg
            _ = 1 / (80 * (quota : ℝ) / η_freq + 1) := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div]
        calc
          (4 * Real.exp (-(T : ℝ) * δ ^ 2 / 8)) / η_freq
            ≤ (4 * (1 / (80 * (quota : ℝ) / η_freq + 1))) / η_freq :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le (by norm_num)) hηp.le
          _ = 4 / (η_freq * (80 * (quota : ℝ) / η_freq + 1)) := by field_simp [hηp.ne']
      calc
        (∑ T ∈ Icc quota (2 * quota), (4 * Real.exp (-(T : ℝ) * δ ^ 2 / 8)) / η_freq)
          ≤ ((Icc quota (2 * quota)).card : ℝ) * (4 / (η_freq * (80 * (quota : ℝ) / η_freq + 1))) := by
            refine (sum_le_sum hterm).trans_eq ?_; rw [sum_const, nsmul_eq_mul]
        _ ≤ (2 * (quota : ℝ)) * (4 / (η_freq * (80 * (quota : ℝ) / η_freq + 1))) :=
            mul_le_mul_of_nonneg_right hcard_pref (by positivity)
        _ ≤ 1 / 10 := by
            have hden : 0 < η_freq * (80 * (quota : ℝ) / η_freq + 1) := by positivity
            have hrew : η_freq * (80 * (quota : ℝ) / η_freq + 1) = 80 * (quota : ℝ) + η_freq := by field_simp [hηp.ne']
            rw [mul_div_assoc', div_le_div_iff₀ hden (by norm_num)]; linarith
    have hp6 : (∑ T ∈ Icc quota (2 * quota),
        (V.card : ℝ) * Real.exp (-(Δ_pair T) ^ 2 / (2 * (T : ℝ) * (b_mult : ℝ) ^ 2))) ≤ 1 / 10 := by
      have hterm : ∀ T ∈ Icc quota (2 * quota),
          (V.card : ℝ) * Real.exp (-(Δ_pair T) ^ 2 / (2 * (T : ℝ) * (b_mult : ℝ) ^ 2)) ≤
            (V.card : ℝ) / (20 * (quota : ℝ) * (V.card : ℝ) + 1) := by
        intro T hT
        have harg : -((Δ_pair T) ^ 2 / (2 * (T : ℝ) * (b_mult : ℝ) ^ 2)) ≤
            -Real.log (20 * (quota : ℝ) * (V.card : ℝ) + 1) := by linarith [hT6_all T hT]
        have hexp_le : Real.exp (-(Δ_pair T) ^ 2 / (2 * (T : ℝ) * (b_mult : ℝ) ^ 2)) ≤
            1 / (20 * (quota : ℝ) * (V.card : ℝ) + 1) := by
          calc
            Real.exp (-(Δ_pair T) ^ 2 / (2 * (T : ℝ) * (b_mult : ℝ) ^ 2))
              = Real.exp (-((Δ_pair T) ^ 2 / (2 * (T : ℝ) * (b_mult : ℝ) ^ 2))) := by congr 1; ring
            _ ≤ Real.exp (-Real.log (20 * (quota : ℝ) * (V.card : ℝ) + 1)) := Real.exp_le_exp.2 harg
            _ = 1 / (20 * (quota : ℝ) * (V.card : ℝ) + 1) := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div]
        calc
          (V.card : ℝ) * Real.exp (-(Δ_pair T) ^ 2 / (2 * (T : ℝ) * (b_mult : ℝ) ^ 2))
            ≤ (V.card : ℝ) * (1 / (20 * (quota : ℝ) * (V.card : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left hexp_le (Nat.cast_nonneg _)
          _ = (V.card : ℝ) / (20 * (quota : ℝ) * (V.card : ℝ) + 1) := by ring
      calc
        _ ≤ ((Icc quota (2 * quota)).card : ℝ) * ((V.card : ℝ) / (20 * (quota : ℝ) * (V.card : ℝ) + 1)) := by
            refine (sum_le_sum hterm).trans_eq ?_; rw [sum_const, nsmul_eq_mul]
        _ ≤ (2 * (quota : ℝ)) * ((V.card : ℝ) / (20 * (quota : ℝ) * (V.card : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right hcard_pref (by positivity)
        _ ≤ 1 / 10 := by rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hp7 : (∑ T ∈ Icc quota (2 * quota),
        (V.card : ℝ) * Real.exp (-(T : ℝ) * δ_merge ^ 2 / (2 * D_old ^ 2))) ≤ 1 / 10 := by
      have hterm : ∀ T ∈ Icc quota (2 * quota),
          (V.card : ℝ) * Real.exp (-(T : ℝ) * δ_merge ^ 2 / (2 * D_old ^ 2)) ≤
            (V.card : ℝ) / (20 * (quota : ℝ) * (V.card : ℝ) + 1) := by
        intro T hT
        have hqT : (quota : ℝ) ≤ (T : ℝ) := Nat.cast_le.2 (mem_Icc.1 hT).1
        have harg : -((T : ℝ) * δ_merge ^ 2 / (2 * D_old ^ 2)) ≤
            -Real.log (20 * (quota : ℝ) * (V.card : ℝ) + 1) := by
          have : (quota : ℝ) * δ_merge ^ 2 / (2 * D_old ^ 2) ≤ (T : ℝ) * δ_merge ^ 2 / (2 * D_old ^ 2) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hqT (sq_nonneg δ_merge)) (by positivity)
          linarith
        have hexp_le : Real.exp (-(T : ℝ) * δ_merge ^ 2 / (2 * D_old ^ 2)) ≤
            1 / (20 * (quota : ℝ) * (V.card : ℝ) + 1) := by
          calc
            Real.exp (-(T : ℝ) * δ_merge ^ 2 / (2 * D_old ^ 2))
              = Real.exp (-((T : ℝ) * δ_merge ^ 2 / (2 * D_old ^ 2))) := by congr 1; ring
            _ ≤ Real.exp (-Real.log (20 * (quota : ℝ) * (V.card : ℝ) + 1)) := Real.exp_le_exp.2 harg
            _ = 1 / (20 * (quota : ℝ) * (V.card : ℝ) + 1) := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div]
        calc
          (V.card : ℝ) * Real.exp (-(T : ℝ) * δ_merge ^ 2 / (2 * D_old ^ 2))
            ≤ (V.card : ℝ) * (1 / (20 * (quota : ℝ) * (V.card : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left hexp_le (Nat.cast_nonneg _)
          _ = (V.card : ℝ) / (20 * (quota : ℝ) * (V.card : ℝ) + 1) := by ring
      calc
        _ ≤ ((Icc quota (2 * quota)).card : ℝ) * ((V.card : ℝ) / (20 * (quota : ℝ) * (V.card : ℝ) + 1)) := by
            refine (sum_le_sum hterm).trans_eq ?_; rw [sum_const, nsmul_eq_mul]
        _ ≤ (2 * (quota : ℝ)) * ((V.card : ℝ) / (20 * (quota : ℝ) * (V.card : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right hcard_pref (by positivity)
        _ ≤ 1 / 10 := by rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hp8 : Real.exp (-Δw ^ 2 / (2 * (win.N : ℝ) * (B : ℝ) ^ 2)) ≤ 1 / 10 :=
      (Real.exp_le_exp.2 (by rw [div_le_iff₀ (by positivity)]; linarith)).trans exp_neg_three_le_tenth
    have hp9 : Real.exp (-Δr ^ 2 / (2 * (win.N : ℝ))) ≤ 1 / 10 :=
      (Real.exp_le_exp.2 (by rw [div_le_iff₀ (by positivity)]; linarith)).trans exp_neg_three_le_tenth
    linarith
  have hn_pos : 0 < n_real := by linarith
  obtain ⟨act_step, r, posSet, R_ord, hcard, hle_2q, heps_1e4, hδ_eq, hs_eq, hη_eq,
    ⟨hR_nn, _, hR_route⟩, heps_ord, ⟨hpos_card, hpos_mem, hact_iff_cut⟩,
    ⟨x_out, hxout_eq, hxout_mid⟩, hM_mid, hsample_range, hocc, hout_atom, hpair_V, hmerge_V, _⟩ :=
    adaptive_step_exists_full valid s win.gate win.hg win.N win.cut quota hcut win.hgate
      hquota_pos win.hN p_law q_law xp yq hxp_eq hyq_eq D M hM hcost hxp hyq
      16 Wold s₀_step (by norm_num) hWold_pos hs0_nn hsmall₁ hsmall₂ B hfee
      α ε Δw Δr hα0 hα1 hα_eq (by dsimp only [ε]; norm_num) (by dsimp only [ε]; norm_num)
      (by dsimp only [Δw]; positivity) (by dsimp only [Δr]; positivity)
      hcrude cap_in hcap0 hcap_in ζ_law D_old δ_merge hD_old_pos hδ_merge hD_old
      b₀ bmax b_mult V δ s_cut η_freq
      (by dsimp only [δ]; positivity) (by dsimp only [s_cut]; positivity) (by dsimp only [η_freq]; positivity)
      Δ_pair (fun T _ => by dsimp only [Δ_pair]; positivity) hprob
  let s_mid := replayPrefix valid s act_step win.cut hcut
  have hwarm_bound : (pos + win.cut) + win.warm ≤ n := by omega
  obtain ⟨G_w, hGw_loss, hGw_card⟩ := hwarm
  have hM_2M := actual_sparse_warmup valid s_mid (fun _ => none) win.warm D M hwarm_bound G_w
    hGw_loss (fun _ _ _ => rfl) hM_mid hGw_card
  let act_win := appendAct win.cut act_step (fun _ => none)
  have happ_val := replayPrefix_append_val valid s act_step (fun _ => none) win.cut win.warm
    hcut hwarm_bound hcut_warm
  let s_next := replayPrefix valid s act_win (win.cut + win.warm) hcut_warm
  have hs_sub : s.val ⊆ s_next.val := replayPrefix_subset valid s act_win (win.cut + win.warm) hcut_warm
  have hmid_sub_next : s_mid.val ⊆ s_next.val := by
    rw [← happ_val]
    exact replayPrefix_subset valid s_mid (fun _ => none) win.warm hwarm_bound
  have hM_next : D ≤ (s_next.val.filter fun a => 2 * M ≤ a).card := by
    rw [← happ_val]; exact hM_2M
  have hR_route_full : R_ord ≤ ∑ k ∈ (range (win.cut + win.warm)).filter (fun k => act_win k = none),
      routeOrdinaryLoss valid s act_win k := by
    have hsplit := routeOrdinaryLoss_append_split valid s s_mid act_step (fun _ => none) win.cut win.warm
      rfl hcut hcut_warm rfl
    have hwarm_nn : 0 ≤ ∑ k ∈ (range win.warm).filter (fun _ : ℕ => (none : Option (ℕ × ℕ)) = none),
        routeOrdinaryLoss valid s_mid (fun _ => none) k :=
      sum_nonneg (fun k _ => routeOrdinaryLoss_nonneg valid s_mid (fun _ => none) k)
    dsimp only [act_win]
    linarith
  have hact_iff_full : ∀ k < win.cut + win.warm, (act_win k).isSome = true ↔ pos + k ∈ posSet := by
    intro k hk
    dsimp only [act_win, appendAct]
    by_cases hlt : k < win.cut
    · simp only [hlt, ↓reduceIte]
      exact hact_iff_cut k hlt
    · simp only [hlt, ↓reduceIte]
      constructor
      · intro h; simp at h
      · intro hmem
        obtain ⟨i, hi, heq⟩ := hpos_mem (pos + k) hmem
        have : win.gate i < win.cut := win.hgate i hi
        omega
  have hpair_slack := auto_pair_slack K_real L_p quota hK hL1 hKL2 hq_ge
  have hpair_all : ∀ z : ℤ, OriginalOuter.atom (prodWeight (prefixWeight : Fin r.T → ℝ) prefixWeight)
      (fun ab => r.sample ab.1 + r.sample ab.2) z ≤ canonCap K_real L_p j := by
    intro z
    by_cases hz : z ∈ V
    · have h1 := hpair_V z hz
      have hqT : (quota : ℝ) ≤ (r.T : ℝ) := by
        have : quota ≤ r.T := by rw [r.length_eq, hcard]; omega
        exact_mod_cast this
      have hTp : (0 : ℝ) < (r.T : ℝ) := by linarith
      have h2 : (2 * Δ_pair r.T + (b_mult : ℝ)) / (r.T : ℝ) ^ 2 ≤ 0.003 / (L_p * K_real) := by
        dsimp only [Δ_pair, b_mult]
        have hrew : (2 * ((1e-3 : ℝ) * (r.T : ℝ) ^ 2 / (L_p * K_real)) + (canonBMult (2 * quota) : ℝ)) / (r.T : ℝ) ^ 2 =
            0.002 / (L_p * K_real) + (canonBMult (2 * quota) : ℝ) / (r.T : ℝ) ^ 2 := by
          have hT2ne : (r.T : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hTp.ne'
          rw [add_div]
          congr 1
          have hnum : 2 * ((1e-3 : ℝ) * (r.T : ℝ) ^ 2 / (L_p * K_real)) = (0.002 / (L_p * K_real)) * (r.T : ℝ) ^ 2 := by ring
          rw [hnum, mul_div_cancel_right₀ _ hT2ne]
        rw [hrew]
        have hbm_div : (canonBMult (2 * quota) : ℝ) / (r.T : ℝ) ^ 2 ≤ 0.001 / (L_p * K_real) := by
          have hle_q : (canonBMult (2 * quota) : ℝ) / (r.T : ℝ) ^ 2 ≤ (canonBMult (2 * quota) : ℝ) / (quota : ℝ) ^ 2 :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (pow_le_pow_left₀ (by positivity) hqT 2)
          refine hle_q.trans ?_
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
        have hsum003 : 0.002 / (L_p * K_real) + 0.001 / (L_p * K_real) = 0.003 / (L_p * K_real) := by ring
        linarith [hbm_div, hsum003]
      unfold canonCap
      dsimp only [cap_in] at h1
      have hcap_sum : 2 * (1.01 : ℝ) ^ (j - 1) / (L_p * K_real) + 0.003 / (L_p * K_real) =
          (2 * (1.01 : ℝ) ^ (j - 1) + 0.003) / (L_p * K_real) := by ring
      linarith [h1, h2, hcap_sum]
    · have hzero : OriginalOuter.atom (prodWeight (prefixWeight : Fin r.T → ℝ) prefixWeight)
          (fun ab => r.sample ab.1 + r.sample ab.2) z = 0 := by
        unfold OriginalOuter.atom
        apply Finset.sum_eq_zero
        intro ab _
        split_ifs with heq
        · exfalso
          apply hz
          have h1 := hsample_range ab.1
          have h2 := hsample_range ab.2
          have hM_le : (2 * (M : ℤ)) ≤ (M_max : ℤ) := by exact_mod_cast h2M_max
          dsimp only [V]
          rw [← heq]
          exact mem_Icc.2 ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2, hM_le]⟩
        · rfl
      rw [hzero]
      exact canonCap_nonneg K_real L_p j hKp.le hLp.le
  have hout_selfconv : ∀ z : ℤ, OriginalOuter.atom (r.out.combine r.out).w (r.out.combine r.out).x z ≤
      2 * (1.01 : ℝ) ^ j / (L_p * K_real) := by
    have hB : 2 ≤ 2 * (1.01 : ℝ) ^ (j - 1) := by
      have : (1 : ℝ) ≤ (1.01 : ℝ) ^ (j - 1) := one_le_pow₀ (by norm_num)
      linarith
    have hstep := retained_out_selfconv_bound r (2 * (1.01 : ℝ) ^ (j - 1)) (L_p * K_real)
      hB (mul_pos hLp hKp) heps_1e4 hpair_all
    have hpow : 1.01 * (2 * (1.01 : ℝ) ^ (j - 1)) = 2 * (1.01 : ℝ) ^ j := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      simp only [Nat.succ_sub_one, pow_succ]; ring
    intro z
    have hz := hstep z
    rwa [hpow] at hz
  have hmerge_all : ∀ z : ℤ, OriginalOuter.atom (r.out.combine ζ_law).w (r.out.combine ζ_law).x z ≤
      (1 + (1e-4 : ℝ)) * (2 * (1.01 : ℝ) ^ (j - 1) / (L_p * K_real) + δ_merge) := by
    intro z
    by_cases hz : z ∈ V
    · exact hmerge_V z hz
    · have hzero : OriginalOuter.atom (r.out.combine ζ_law).w (r.out.combine ζ_law).x z = 0 := by
        unfold OriginalOuter.atom
        apply Finset.sum_eq_zero
        intro ac _
        split_ifs with heq
        · exfalso
          apply hz
          change r.out.x ac.1 + ζ_law.x ac.2 = z at heq
          rw [hxout_eq ac.1, hzζ_eq ac.2] at heq
          have h1 := (hxout_mid ac.1).2
          have h2 := hzζ ac.2
          dsimp only [V]
          refine mem_Icc.2 ⟨by omega, ?_⟩
          have : (x_out ac.1 : ℤ) + (zζ ac.2 : ℤ) ≤ 4 * (M_max : ℤ) := by omega
          omega
        · rfl
      rw [hzero]; positivity
  have hout_small : ∀ U : Finset ℤ, U.card < D →
      setMass r.out.w r.out.x U ≤ 16 * ((U.card : ℝ) + (canonB0 K_real L_p : ℝ)) / (quota : ℝ) := by
    intro U hU
    rw [retained_out_set_mass]
    have hU_bmax : U.card ≤ bmax := (le_of_lt hU).trans ((le_max_left D _).trans (le_max_right b₀ _))
    have hm := all_small_sets_retained r.S r.pos r.sample b₀ bmax (le_max_left _ _) hocc U hU_bmax
    simpa [hcard] using hm
  have heps_row : r.eps ≤
      102400 * ((j : ℝ) ^ 2 * K_real / (thetaLevel K_real L_p Wold j * L_p * Wold)) *
        (R_ord / K_real ^ 2) +
      386 * (1 / L_p ^ 2 + n_real ^ (-1 / 10 : ℝ)) := by
    have hα_div : α / (quota : ℝ) = 2 / (win.N : ℝ) := by
      rw [div_eq_div_iff (by positivity) hNp_R.ne']; linarith
    have hΔw_term : 16 * α / Wold * (2 * Δw) / (quota : ℝ) ≤ 256 / L_p ^ 2 := by
      have hrew : 16 * α / Wold * (2 * Δw) / (quota : ℝ) =
          64 * Real.sqrt 6 * (B : ℝ) / (Wold * Real.sqrt (win.N : ℝ)) := by
        calc
          16 * α / Wold * (2 * Δw) / (quota : ℝ)
            = 32 * (α / (quota : ℝ)) * Δw / Wold := by ring
          _ = 32 * (2 / (win.N : ℝ)) * (Real.sqrt (6 * (win.N : ℝ)) * (B : ℝ)) / Wold := by
              rw [hα_div]
          _ = 64 * (Real.sqrt 6 * Real.sqrt (win.N : ℝ)) * (B : ℝ) / (Wold * (win.N : ℝ)) := by
              rw [Real.sqrt_mul (by norm_num)]; ring
          _ = 64 * Real.sqrt 6 * (B : ℝ) / (Wold * Real.sqrt (win.N : ℝ)) := by
              have hsNp : 0 < Real.sqrt (win.N : ℝ) := Real.sqrt_pos.2 hNp_R
              rw [div_eq_div_iff (by positivity) (by positivity)]
              have hsqN : Real.sqrt (win.N : ℝ) * Real.sqrt (win.N : ℝ) = (win.N : ℝ) :=
                Real.mul_self_sqrt hNp_R.le
              calc 64 * (Real.sqrt 6 * Real.sqrt (win.N : ℝ)) * (B : ℝ) * (Wold * Real.sqrt (win.N : ℝ))
                  = 64 * Real.sqrt 6 * (B : ℝ) * Wold * (Real.sqrt (win.N : ℝ) * Real.sqrt (win.N : ℝ)) := by ring
                _ = 64 * Real.sqrt 6 * (B : ℝ) * (Wold * (win.N : ℝ)) := by rw [hsqN]; ring
      rw [hrew]
      have hsq6 : Real.sqrt 6 ≤ 3 := by
        rw [Real.sqrt_le_iff]; norm_num
      have hsqN_ge : 256 * L_p ^ 2 ≤ Real.sqrt (win.N : ℝ) := by
        have hsq : (256 * L_p ^ 2) ^ 2 ≤ (win.N : ℝ) := by
          have : (256 * L_p ^ 2) ^ 2 = (2 : ℝ) ^ 16 * L_p ^ 4 := by ring
          linarith
        have hrt := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (by positivity)] at hrt
      have hW_ge_K : K_real ≤ Wold := by linarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : 64 * Real.sqrt 6 * (B : ℝ) * L_p ^ 2 ≤ 64 * 3 * (128 * K_real) * L_p ^ 2 := by
        have := mul_le_mul hsq6 hB_le hB_pos.le (by norm_num)
        nlinarith
      have h2 : 256 * (K_real * (256 * L_p ^ 2)) ≤ 256 * (Wold * Real.sqrt (win.N : ℝ)) := by
        have := mul_le_mul hW_ge_K hsqN_ge (by positivity) hWold_pos.le
        linarith
      have h12 : 64 * 3 * (128 * K_real) * L_p ^ 2 ≤ 256 * (K_real * (256 * L_p ^ 2)) := by
        have hKL_nn : 0 ≤ K_real * L_p ^ 2 := by positivity
        nlinarith
      linarith [h1, h2, h12]
    have hs0_term : 16 * α / Wold * ((win.N : ℝ) * (2 * s₀_step)) / (quota : ℝ) ≤ 128 / L_p ^ 2 := by
      have hrew : 16 * α / Wold * ((win.N : ℝ) * (2 * s₀_step)) / (quota : ℝ) = 64 * s₀_step / Wold := by
        calc
          16 * α / Wold * ((win.N : ℝ) * (2 * s₀_step)) / (quota : ℝ)
            = 32 * ((α * (win.N : ℝ)) / (quota : ℝ)) * s₀_step / Wold := by ring
          _ = 32 * ((2 * (quota : ℝ)) / (quota : ℝ)) * s₀_step / Wold := by rw [hα_eq]
          _ = 64 * s₀_step / Wold := by field_simp [(show (0 : ℝ) < (quota : ℝ) by linarith).ne']; ring
      rw [hrew]
      have hW_ge_K : K_real ≤ Wold := by linarith
      have h1 : 64 * s₀_step / Wold ≤ 64 * (2 * (K_real / L_p ^ 2)) / K_real :=
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs0_le (by norm_num)) hWold_pos.le).trans
          (div_le_div_of_nonneg_left (by positivity) hKp hW_ge_K)
      have h2 : 64 * (2 * (K_real / L_p ^ 2)) / K_real = 128 / L_p ^ 2 := by
        field_simp [hKp.ne', hLp.ne']; ring
      linarith
    have hΔr_term : Δr / (quota : ℝ) ≤ 2 / L_p ^ 2 := by
      dsimp only [Δr]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq : (Real.sqrt (6 * (win.N : ℝ)) * L_p ^ 2) ^ 2 ≤ (2 * (quota : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        have h6 : 6 * (win.N : ℝ) * (L_p ^ 2) ^ 2 = (6 / 32 : ℝ) * (32 * L_p ^ 4 * (win.N : ℝ)) := by ring
        have h4 : (2 * (quota : ℝ)) ^ 2 = 4 * (poolSize K_real L_p j : ℝ) ^ 2 := by dsimp only [quota]; ring
        rw [h6, h4]
        have hnn : 0 ≤ (poolSize K_real L_p j : ℝ) ^ 2 := sq_nonneg _
        linarith [hN_ub]
      have hrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hrt
    exact rejection_eps_to_row_form r.eps K_real L_p Wold n_real (thetaLevel K_real L_p Wold j)
      R_ord α Δw Δr s₀_step win.N quota j hK hL1 hWold_pos (by linarith)
      (thetaLevel_pos K_real L_p Wold j hLp) hR_nn win.hN hquota_ge1 hj hα_eq hN_theta
      hΔw_term hs0_term hΔr_term heps_ord
  refine ⟨act_win, r, posSet, R_ord, hs_sub, hM_next,
    ⟨hcard, hle_2q, heps_1e4⟩,
    ⟨hR_nn, hR_route_full⟩,
    ⟨hpos_card, hpos_mem, hact_iff_full⟩,
    ⟨x_out, hxout_eq, fun a => ⟨hmid_sub_next (hxout_mid a).1, (hxout_mid a).2.1, (hxout_mid a).2.2⟩⟩,
    hocc, hout_small, hout_atom, hpair_all, hout_selfconv, hmerge_all, ?_⟩
  intro h hh96
  have hrf := r.row_frequency h n_real hn hh96 hδ_eq hs_eq (by rw [hη_eq])
  exact ⟨hrf.1, hrf.2, heps_row⟩

/-- Unconditional induction constructing `SumTrace (originalMixtures G p) k r_k.out` for `1 ≤ k ≤ d p`,
tracking the unified action schedule `act_sum`, per-level sampling position sets `posSets_p`,
per-level ordinary losses `R_p`, and (when `k = d p` and `2 ≤ p`) the true §4 merge proposal atom cap
`2 * (1.01)^(d p) / (L p * K_real)` against the fixed preceding law `ζ_prev`. -/
theorem sum_trace_unconditional {K : Type} [Field K] [CharZero K]
    {P : Route K} {n bound pos₀ pos_p D M₀ M_start M_max g p k : ℕ}
    (valid : P.Valid bound n) (s₀ : Reach P pos₀) (s_start : Reach P pos_p)
    (G : ℕ → Finset ℕ) (L : ℕ → ℝ) (d : ℕ → ℕ)
    (sumWin : ℕ → ℕ → GateWindow P n) (mergeWin : ℕ → GateWindow P n)
    (ζ_prev : Law) (zζ_prev : ζ_prev.A → ℕ)
    (hzζ_eq : ∀ c, ζ_prev.x c = (zζ_prev c : ℤ))
    (hzζ_le : ∀ c, zζ_prev c ≤ M_max)
    (K_real n_real : ℝ) (B : ℝ≥0)
    (hD_prev : 2 ≤ p → ∀ z : ℤ, OriginalOuter.atom ζ_prev.w ζ_prev.x z ≤ canonDold K_real L d p)
    (hp : p ∈ Icc 1 g) (hk1 : 1 ≤ k) (hk_le : k ≤ d p)
    (hpos_p : pos_p = pos₀ + (if p ≤ 1 then 0 else winPrepCut sumWin mergeWin d (p - 1)))
    (hs₀_sub : s₀.val ⊆ s_start.val)
    (hM₀_le : M₀ ≤ M_start)
    (hM_max_k : 2 ^ k * M_start ≤ M_max)
    (hM_start : D ≤ (s_start.val.filter fun a => M_start ≤ a).card)
    (hcut_k : pos_p + winSumCut sumWin p k ≤ n)
    (hK : 1 ≤ K_real) (hL_ge : ∀ i ∈ Icc 1 g, (2 : ℝ) ^ 20 ≤ L i) (hn : 256 ≤ n_real)
    (hscale : ∀ i, 1 ≤ i → i < g → (3 / 2 : ℝ) * L (i + 1) ≤ L i)
    (hB_pos : 0 < (B : ℝ)) (hB_le : (B : ℝ) ≤ 128 * K_real)
    (hKL2 : L p ^ 2 ≤ K_real) (hKn : K_real ≤ n_real / logTwo n_real)
    (hL_pool : ∀ j ∈ Icc 1 (d p + 1), (2 : ℝ) ^ 28 ≤ (L p) ^ (1 / (32 * Real.sqrt (j : ℝ))))
    (hG : ∀ i ∈ Icc 1 g, 0 < (G i).card)
    (hsize_lb : ∀ i ∈ Icc 1 g, L i * (n_real / logTwo n_real) / 2 ≤ ((G i).card : ℝ))
    (hsub : ∀ i ∈ Icc 1 g, G i ⊆ s₀.val)
    (hpos_G : ∀ i ∈ Icc 1 g, ∀ z ∈ G i, 0 < z ∧ z ≤ M₀)
    (hd_log : (d p : ℝ) ≤ 3 * (Real.log (L p) / Real.log 2))
    (hcost_s : ∀ j < k, ∀ i,
      sumStartPos pos₀ sumWin mergeWin d p j + (sumWin p j).gate i < n →
        P.loss ⊤ (sumStartPos pos₀ sumWin mergeWin d p j + (sumWin p j).gate i) < D)
    (hfee_s : ∀ j < k, ∀ i,
      sumStartPos pos₀ sumWin mergeWin d p j + (sumWin p j).gate i < n →
        (P.loss ⊤ (sumStartPos pos₀ sumWin mergeWin d p j + (sumWin p j).gate i) : ℝ) ≤ B)
    (hwarm_s : ∀ j < k, ∃ G_w : Finset ℕ,
      (∀ i < (sumWin p j).warm, i ∈ G_w →
        P.loss ⊤ (sumStartPos pos₀ sumWin mergeWin d p j + (sumWin p j).cut + i) < D) ∧
      D ≤ ((range (sumWin p j).warm).filter fun i => i ∈ G_w).card)
    (h4qN_s : ∀ j < k, 4 * poolSize K_real (L p) (j + 1) ≤ (sumWin p j).N)
    (hN_theta_s : ∀ j < k,
      (1 / 1600 : ℝ) * thetaLevel K_real (L p) (canonWold K_real L d p (j + 1)) (j + 1) * L p * K_real /
        ((j + 1 : ℕ) : ℝ) ^ 2 ≤ ((sumWin p j).N : ℝ))
    (hN_err_s : ∀ j < k, (2 : ℝ) ^ 16 * L p ^ 4 ≤ ((sumWin p j).N : ℝ))
    (hN_ub_s : ∀ j < k, 32 * L p ^ 4 * ((sumWin p j).N : ℝ) ≤ (poolSize K_real (L p) (j + 1) : ℝ) ^ 2)
    (hT5_s : ∀ j < k,
      Real.log (80 * (poolSize K_real (L p) (j + 1) : ℝ) / n_real ^ (-12 : ℝ) + 1) ≤
        (poolSize K_real (L p) (j + 1) : ℝ) * (n_real ^ (-9 / 20 : ℝ)) ^ 2 / 8)
    (hT6_s : ∀ j < k,
      Real.log (20 * (poolSize K_real (L p) (j + 1) : ℝ) * ((Icc 0 (4 * (M_max : ℤ))).card : ℝ) + 1) ≤
        (1e-3 : ℝ) ^ 2 * (poolSize K_real (L p) (j + 1) : ℝ) ^ 3 /
          (2 * L p ^ 2 * K_real ^ 2 * (canonBMult (2 * poolSize K_real (L p) (j + 1)) : ℝ) ^ 2))
    (hT7_pre : 2 ≤ p → k = d p →
      Real.log (20 * (poolSize K_real (L p) (d p) : ℝ) * ((Icc 0 (4 * (M_max : ℤ))).card : ℝ) + 1) ≤
        (poolSize K_real (L p) (d p) : ℝ) * (1e-3 / (L p * K_real)) ^ 2 /
          (2 * (canonDold K_real L d p) ^ 2)) :
    ∃ (act_sum : ℕ → Option (ℕ × ℕ)) (M_law : Law) (r_k : RetainedLevel M_law)
      (st : SumTrace (originalMixtures G p) k r_k.out)
      (posSets_p : ℕ → Finset ℕ) (R_p : ℕ → ℝ),
      let s_end := replayPrefix valid s_start act_sum (winSumCut sumWin p k) hcut_k
      s_start.val ⊆ s_end.val ∧
      D ≤ (s_end.val.filter fun a => 2 ^ k * M_start ≤ a).card ∧
      (r_k.S.card = poolSize K_real (L p) k ∧ r_k.T ≤ 2 * poolSize K_real (L p) k ∧ r_k.eps ≤ 1e-4) ∧
      (∃ x_out : r_k.out.A → ℕ,
        (∀ a, r_k.out.x a = (x_out a : ℤ)) ∧
        (∀ a, x_out a ∈ s_end.val ∧ 0 < x_out a ∧ x_out a ≤ 2 ^ k * M_start)) ∧
      (∀ b, canonB0 K_real (L p) ≤ b → b ≤ max (canonB0 K_real (L p)) (max D ⌈128 * K_real⌉₊) →
        ¬ ∃ J : Finset (Fin r_k.T), J.card = 16 * b ∧ (J.image r_k.sample).card ≤ b) ∧
      (∀ U : Finset ℤ, U.card < D →
        setMass r_k.out.w r_k.out.x U ≤
          16 * ((U.card : ℝ) + (canonB0 K_real (L p) : ℝ)) / (poolSize K_real (L p) k : ℝ)) ∧
      (∀ z : ℤ, OriginalOuter.atom r_k.out.w r_k.out.x z ≤
        (canonBMult (2 * poolSize K_real (L p) k) : ℝ) / (poolSize K_real (L p) k : ℝ)) ∧
      (∀ z : ℤ, OriginalOuter.atom (prodWeight (prefixWeight : Fin r_k.T → ℝ) prefixWeight)
        (fun ab => r_k.sample ab.1 + r_k.sample ab.2) z ≤ canonCap K_real (L p) k) ∧
      (∀ z : ℤ, OriginalOuter.atom (r_k.out.combine r_k.out).w (r_k.out.combine r_k.out).x z ≤
        2 * (1.01 : ℝ) ^ k / (L p * K_real)) ∧
      (2 ≤ p → k = d p → ∀ z : ℤ,
        OriginalOuter.atom (r_k.out.combine ζ_prev).w (r_k.out.combine ζ_prev).x z ≤
          2 * (1.01 : ℝ) ^ (d p) / (L p * K_real)) ∧
      (∀ j ∈ Icc 1 k, 0 ≤ R_p j) ∧
      ((∑ j ∈ Icc 1 k, R_p j) ≤
        ∑ u ∈ (range (winSumCut sumWin p k)).filter (fun u => act_sum u = none),
          routeOrdinaryLoss valid s_start act_sum u) ∧
      (∀ j ∈ Icc 1 k,
        (posSets_p j).card = poolSize K_real (L p) j ∧
        ∀ u ∈ posSets_p j, ∃ i < (sumWin p (j - 1)).N,
          u = sumStartPos pos₀ sumWin mergeWin d p (j - 1) + (sumWin p (j - 1)).gate i) ∧
      (∀ u < winSumCut sumWin p k,
        (act_sum u).isSome = true ↔ pos_p + u ∈ (Icc 1 k).biUnion posSets_p) ∧
      (∀ h : ℕ, 96 ≤ 2 * h → ∀ z ∈ st.taggedRows h,
        z.2.rel = n_real ^ (-1 / 5 : ℝ) ∧
        z.2.err ≤ 2 * n_real ^ (-12 : ℝ) ∧
        z.2.eps ≤
          102400 * ((z.1 : ℝ) ^ 2 * K_real /
            (thetaLevel K_real (L p) (canonWold K_real L d p z.1) z.1 * L p *
              canonWold K_real L d p z.1)) * (R_p z.1 / K_real ^ 2) +
          386 * (1 / L p ^ 2 + n_real ^ (-1 / 10 : ℝ))) := by
  have hL_pos_all : ∀ i ∈ Icc 1 g, 0 < L i := fun i hi =>
    (by positivity : (0 : ℝ) < (2 : ℝ) ^ 20).trans_le (hL_ge i hi)
  have hLp_ge := hL_ge p hp
  have hLp_pos := hL_pos_all p hp
  have hLp1 : 1 ≤ L p := (by norm_num : (1 : ℝ) ≤ (2 : ℝ) ^ 20).trans hLp_ge
  have h1_mem : 1 ∈ Icc 1 g := mem_Icc.2 ⟨le_rfl, (mem_Icc.1 hp).1.trans (mem_Icc.1 hp).2⟩
  have hT6_implies_half_q : ∀ j_idx < k,
      Real.log (20 * (poolSize K_real (L p) (j_idx + 1) : ℝ) * ((Icc 0 (4 * (M_max : ℤ))).card : ℝ) + 1) ≤
        (poolSize K_real (L p) (j_idx + 1) : ℝ) * (1 : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2) := by
    intro j_idx hj_lt
    refine (hT6_s j_idx hj_lt).trans ?_
    set q := poolSize K_real (L p) (j_idx + 1)
    have hps_le : (q : ℝ) ≤ 2 * K_real * L p := by
      have h1 := poolSize_le_base K_real (L p) (j_idx + 1) hK hLp1 (by omega)
      have h2 : (L p) ^ (1 / 32 : ℝ) ≤ L p := by
        calc
          (L p) ^ (1 / 32 : ℝ) ≤ (L p) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hLp1 (by norm_num)
          _ = L p := Real.rpow_one _
      nlinarith
    have hq_sq : (q : ℝ) ^ 2 ≤ 4 * L p ^ 2 * K_real ^ 2 := by
      have : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      nlinarith
    have hbm10 : (10 : ℝ) ≤ (canonBMult (2 * q) : ℝ) := by exact_mod_cast canonBMult_ge_ten (2 * q)
    have hbm_sq : (100 : ℝ) ≤ (canonBMult (2 * q) : ℝ) ^ 2 := by nlinarith
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    simp only [one_pow, mul_one]
    have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    have hLK_sq_nn : 0 ≤ L p ^ 2 * K_real ^ 2 := by positivity
    have h1e6 : (1e-3 : ℝ) ^ 2 * (q : ℝ) ^ 2 ≤ L p ^ 2 * K_real ^ 2 * (canonBMult (2 * q) : ℝ) ^ 2 := by
      have h4 : (1e-3 : ℝ) ^ 2 * (q : ℝ) ^ 2 ≤ 4e-6 * (L p ^ 2 * K_real ^ 2) := by nlinarith
      have h100 : 4e-6 * (L p ^ 2 * K_real ^ 2) ≤ (L p ^ 2 * K_real ^ 2) * (canonBMult (2 * q) : ℝ) ^ 2 := by
        calc 4e-6 * (L p ^ 2 * K_real ^ 2) ≤ 100 * (L p ^ 2 * K_real ^ 2) := by nlinarith
          _ = (L p ^ 2 * K_real ^ 2) * 100 := by ring
          _ ≤ (L p ^ 2 * K_real ^ 2) * (canonBMult (2 * q) : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hbm_sq hLK_sq_nn
      exact h4.trans h100
    calc (1e-3 : ℝ) ^ 2 * (q : ℝ) ^ 3 * 2 = 2 * (q : ℝ) * ((1e-3 : ℝ) ^ 2 * (q : ℝ) ^ 2) := by ring
      _ ≤ 2 * (q : ℝ) * (L p ^ 2 * K_real ^ 2 * (canonBMult (2 * q) : ℝ) ^ 2) := mul_le_mul_of_nonneg_left h1e6 (by positivity)
      _ = (q : ℝ) * (2 * L p ^ 2 * K_real ^ 2 * (canonBMult (2 * q) : ℝ) ^ 2) := by ring
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      have hLp_le_L1 : L p ≤ L 1 := by
        have hgen : ∀ idx, 1 ≤ idx → idx ≤ g → L idx ≤ L 1 := by
          intro idx h1idx hidxg
          induction idx with
          | zero => omega
          | succ r ihr =>
            by_cases hr0 : r = 0
            · subst hr0; exact le_rfl
            · have hprev := ihr (by omega) (by omega)
              have hst := hscale r (by omega) (by omega)
              have := hL_pos_all (r + 1) (mem_Icc.2 ⟨by omega, hidxg⟩)
              linarith
        exact hgen p (mem_Icc.1 hp).1 (mem_Icc.1 hp).2
      have hGp_ge : L p * K_real / 2 ≤ ((G p).card : ℝ) := by
        have := hsize_lb p hp; nlinarith
      have hG1_ge : L p * K_real / 2 ≤ ((G 1).card : ℝ) := by
        have := hsize_lb 1 h1_mem; nlinarith
      obtain ⟨⟨x₀, hx₀_eq, hx₀_props⟩, hmix_mass⟩ :=
        originalMixtures_props G p s_start.val M_start (hG p hp) (hG 1 h1_mem)
          ((hsub p hp).trans hs₀_sub) ((hsub 1 h1_mem).trans hs₀_sub)
          (fun z hz => ⟨(hpos_G p hp z hz).1, (hpos_G p hp z hz).2.trans hM₀_le⟩)
          (fun z hz => ⟨(hpos_G 1 h1_mem z hz).1, (hpos_G 1 h1_mem z hz).2.trans hM₀_le⟩)
      have hWold1_eq : canonWold K_real L d p 1 = L p * K_real / 2 := by
        unfold canonWold; simp
      have hWold1_ge : (2 : ℝ) ^ 28 * K_real ≤ canonWold K_real L d p 1 := by
        rw [hWold1_eq]
        have hpool1 := hL_pool 1 (mem_Icc.2 ⟨le_rfl, by omega⟩)
        simp only [Nat.cast_one, Real.sqrt_one, mul_one] at hpool1
        have hpow32 : ((2 : ℝ) ^ 28) ^ (32 : ℕ) ≤ ((L p) ^ (1 / 32 : ℝ)) ^ (32 : ℕ) :=
          pow_le_pow_left₀ (by positivity) hpool1 32
        have hrhs : ((L p) ^ (1 / 32 : ℝ)) ^ (32 : ℕ) = L p := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hLp_pos.le]; norm_num
        rw [hrhs] at hpow32
        have : (2 : ℝ) ^ 29 ≤ ((2 : ℝ) ^ 28) ^ (32 : ℕ) := by norm_num
        nlinarith
      have hq1_ge : (2 : ℝ) ^ 28 * K_real ≤ (poolSize K_real (L p) 1 : ℝ) := by
        have h1 := poolSize_ge K_real (L p) 1
        have h2 := hL_pool 1 (mem_Icc.2 ⟨le_rfl, by omega⟩)
        nlinarith
      have hsmall₀ : ∀ U : Finset ℤ, U.card < D →
          setMass (originalMixtures G p).w (originalMixtures G p).x U ≤
            16 * ((U.card : ℝ) + 0) / canonWold K_real L d p 1 := by
        intro U _
        rw [hWold1_eq]
        have hm := hmix_mass U
        have h1 : (U.card : ℝ) / ((G p).card : ℝ) ≤ (U.card : ℝ) / (L p * K_real / 2) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hGp_ge
        have h2 : (U.card : ℝ) / ((G 1).card : ℝ) ≤ (U.card : ℝ) / (L p * K_real / 2) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hG1_ge
        have h3 : ((U.card : ℝ) / ((G p).card : ℝ) + (U.card : ℝ) / ((G 1).card : ℝ)) / 2 ≤
            (U.card : ℝ) / (L p * K_real / 2) := by linarith
        have h4 : (U.card : ℝ) / (L p * K_real / 2) ≤ 16 * ((U.card : ℝ) + 0) / (L p * K_real / 2) :=
          div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) U.card]) (by positivity)
        exact hm.trans (h3.trans h4)
      have hcap₀ : ∀ z : ℤ,
          OriginalOuter.atom ((originalMixtures G p).combine (originalMixtures G p)).w
            ((originalMixtures G p).combine (originalMixtures G p)).x z ≤
            2 * (1.01 : ℝ) ^ (1 - 1) / (L p * K_real) := by
        intro z
        simp only [Nat.sub_self, pow_zero, mul_one]
        apply atom_combine_le_of_singleton
        intro y
        have hm := hmix_mass {y}
        simp only [card_singleton, Nat.cast_one] at hm
        have h1 : (1 : ℝ) / ((G p).card : ℝ) ≤ 1 / (L p * K_real / 2) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hGp_ge
        have h2 : (1 : ℝ) / ((G 1).card : ℝ) ≤ 1 / (L p * K_real / 2) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hG1_ge
        have h3 : 1 / (L p * K_real / 2) = 2 / (L p * K_real) := by field_simp [hLp_pos.ne']
        linarith
      have hstart0 : sumStartPos pos₀ sumWin mergeWin d p 0 = pos_p := by
        unfold sumStartPos winSumCut; omega
      have hcut1_eq : winSumCut sumWin p 1 = (sumWin p 0).cut + (sumWin p 0).warm := by
        simp [winSumCut]
      by_cases hpre : 2 ≤ p ∧ 1 = d p
      · have hcut_w : pos_p + ((sumWin p 0).cut + (sumWin p 0).warm) ≤ n := by rw [← hcut1_eq]; exact hcut_k
        obtain ⟨act_1, r_1, posSet_1, R_1, hsub_1, hM_1, hr_1, ⟨hR1_nn, hR1_rt⟩,
          ⟨hp_card, hp_mem, hact_iff⟩, hx_1, hocc_1, hsmall_1, hatom_1, hpair_1, hself_1, hmerge_1, hrow_1⟩ :=
          canonical_step valid s_start (sumWin p 0)
            (originalMixtures G p) (originalMixtures G p) ζ_prev
            x₀ x₀ zζ_prev hx₀_eq hx₀_eq hzζ_eq
            (L p) K_real n_real (canonWold K_real L d p 1) 0 (canonDold K_real L d p) (1e-3 / (L p * K_real)) B
            hcut_w le_rfl (by
              have : (0 : ℝ) ≤ Real.log (L p) / Real.log 2 :=
                div_nonneg (Real.log_nonneg hLp1) (Real.log_nonneg (by norm_num))
              push_cast; linarith)
            hK hLp_ge hn hKL2 hB_pos hB_le hWold1_ge hq1_ge le_rfl (by positivity)
            (by simpa [pow_one] using hM_max_k) hM_start hx₀_props hx₀_props hzζ_le
            (fun i hi => by rw [← hstart0] at hi ⊢; exact hcost_s 0 (by omega) i hi)
            (fun i hi => by rw [← hstart0] at hi ⊢; exact hfee_s 0 (by omega) i hi)
            (by rw [← hstart0]; exact hwarm_s 0 (by omega))
            hsmall₀ hsmall₀ hcap₀
            (canonDold_pos K_real L d p (mem_Icc.1 hp).1 hK (fun i hi => hL_pos_all i (mem_Icc.2 ⟨(mem_Icc.1 hi).1, (mem_Icc.1 hi).2.trans (mem_Icc.1 hp).2⟩)))
            (by positivity) (hD_prev hpre.1)
            (h4qN_s 0 (by omega)) (hN_theta_s 0 (by omega)) (hN_err_s 0 (by omega)) (hN_ub_s 0 (by omega))
            (hT5_s 0 (by omega)) (hT6_s 0 (by omega))
            (by have h7 := hT7_pre hpre.1 hpre.2; rw [← hpre.2] at h7; exact h7)
        have hval_eq : (replayPrefix valid s_start act_1 ((sumWin p 0).cut + (sumWin p 0).warm) hcut_w).val =
            (replayPrefix valid s_start act_1 (winSumCut sumWin p 1) hcut_k).val :=
          replayPrefix_congr_len valid s_start act_1 hcut1_eq.symm hcut_w hcut_k
        refine ⟨act_1, _, r_1, .next .zero r_1, (fun _ => posSet_1), (fun _ => R_1),
          by rwa [← hval_eq], by rw [← hval_eq]; simpa [pow_one] using hM_1, hr_1,
          by obtain ⟨xo, hxo1, hxo2⟩ := hx_1
             exact ⟨xo, hxo1, fun a => ⟨by rw [← hval_eq]; exact (hxo2 a).1, (hxo2 a).2.1, by simpa [pow_one] using (hxo2 a).2.2⟩⟩,
          hocc_1, hsmall_1, hatom_1, hpair_1, by simpa [pow_one] using hself_1,
          fun _ hdp z => by
            rw [← hdp]
            exact (hmerge_1 z).trans (merge_proposal_cap_upgrade K_real (L p) 1 (by linarith) hLp_pos le_rfl),
          fun _ _ => hR1_nn,
          by simp only [Icc_self, sum_singleton]
             convert hR1_rt using 2; rw [hcut1_eq],
          fun j hj => by
            have hj1 : j = 1 := by have := mem_Icc.1 hj; omega
            subst hj1
            refine ⟨hp_card, fun u hu => ?_⟩
            rw [Nat.sub_self, hstart0]; exact hp_mem u hu,
          fun u hu => by
            simp only [Icc_self, singleton_biUnion]
            exact hact_iff u (by rwa [← hcut1_eq]),
          fun h hh96 z hz => by
            simp only [SumTrace.taggedRows, List.mem_cons, List.not_mem_nil, or_false] at hz
            subst hz; exact hrow_1 h hh96⟩
      · have hcut_w : pos_p + ((sumWin p 0).cut + (sumWin p 0).warm) ≤ n := by rw [← hcut1_eq]; exact hcut_k
        obtain ⟨act_1, r_1, posSet_1, R_1, hsub_1, hM_1, hr_1, ⟨hR1_nn, hR1_rt⟩,
          ⟨hp_card, hp_mem, hact_iff⟩, hx_1, hocc_1, hsmall_1, hatom_1, hpair_1, hself_1, _, hrow_1⟩ :=
          canonical_step valid s_start (sumWin p 0)
            (originalMixtures G p) (originalMixtures G p) trivialZeroLaw
            x₀ x₀ (fun _ => 0) hx₀_eq hx₀_eq (fun _ => rfl)
            (L p) K_real n_real (canonWold K_real L d p 1) 0 1 1 B
            hcut_w le_rfl (by
              have : (0 : ℝ) ≤ Real.log (L p) / Real.log 2 :=
                div_nonneg (Real.log_nonneg hLp1) (Real.log_nonneg (by norm_num))
              push_cast; linarith)
            hK hLp_ge hn hKL2 hB_pos hB_le hWold1_ge hq1_ge le_rfl (by positivity)
            (by simpa [pow_one] using hM_max_k) hM_start hx₀_props hx₀_props (fun _ => Nat.zero_le _)
            (fun i hi => by rw [← hstart0] at hi ⊢; exact hcost_s 0 (by omega) i hi)
            (fun i hi => by rw [← hstart0] at hi ⊢; exact hfee_s 0 (by omega) i hi)
            (by rw [← hstart0]; exact hwarm_s 0 (by omega))
            hsmall₀ hsmall₀ hcap₀ (by norm_num) (by norm_num) trivialZeroLaw_atom_le_one
            (h4qN_s 0 (by omega)) (hN_theta_s 0 (by omega)) (hN_err_s 0 (by omega)) (hN_ub_s 0 (by omega))
            (hT5_s 0 (by omega)) (hT6_s 0 (by omega)) (hT6_implies_half_q 0 (by omega))
        have hval_eq : (replayPrefix valid s_start act_1 ((sumWin p 0).cut + (sumWin p 0).warm) hcut_w).val =
            (replayPrefix valid s_start act_1 (winSumCut sumWin p 1) hcut_k).val :=
          replayPrefix_congr_len valid s_start act_1 hcut1_eq.symm hcut_w hcut_k
        refine ⟨act_1, _, r_1, .next .zero r_1, (fun _ => posSet_1), (fun _ => R_1),
          by rwa [← hval_eq], by rw [← hval_eq]; simpa [pow_one] using hM_1, hr_1,
          by obtain ⟨xo, hxo1, hxo2⟩ := hx_1
             exact ⟨xo, hxo1, fun a => ⟨by rw [← hval_eq]; exact (hxo2 a).1, (hxo2 a).2.1, by simpa [pow_one] using (hxo2 a).2.2⟩⟩,
          hocc_1, hsmall_1, hatom_1, hpair_1, by simpa [pow_one] using hself_1,
          fun hp2 hdp => absurd ⟨hp2, hdp⟩ hpre,
          fun _ _ => hR1_nn,
          by simp only [Icc_self, sum_singleton]
             convert hR1_rt using 2; rw [hcut1_eq],
          fun j hj => by
            have hj1 : j = 1 := by have := mem_Icc.1 hj; omega
            subst hj1
            refine ⟨hp_card, fun u hu => ?_⟩
            rw [Nat.sub_self, hstart0]; exact hp_mem u hu,
          fun u hu => by
            simp only [Icc_self, singleton_biUnion]
            exact hact_iff u (by rwa [← hcut1_eq]),
          fun h hh96 z hz => by
            simp only [SumTrace.taggedRows, List.mem_cons, List.not_mem_nil, or_false] at hz
            subst hz; exact hrow_1 h hh96⟩
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have hcut_m : pos_p + winSumCut sumWin p m ≤ n := by
        simp only [winSumCut] at hcut_k; omega
      have hMm_max : 2 ^ m * M_start ≤ M_max := by
        have : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        nlinarith
      obtain ⟨act_m, _, r_m, st_m, posSets_m, R_m, _, hM_m, _, ⟨x_m, hxm_eq, hxm_props⟩,
        _, hsmall_m, _, _, hself_m, _, hRm_nn, hRm_rt, hpos_m_spec, hact_m_iff, hrows_m⟩ :=
        ih hm1 (by omega) hMm_max hcut_m
          (fun j hj => hcost_s j (by omega))
          (fun j hj => hfee_s j (by omega))
          (fun j hj => hwarm_s j (by omega))
          (fun j hj => h4qN_s j (by omega))
          (fun j hj => hN_theta_s j (by omega))
          (fun j hj => hN_err_s j (by omega))
          (fun j hj => hN_ub_s j (by omega))
          (fun j hj => hT5_s j (by omega))
          (fun j hj => hT6_s j (by omega))
          (fun _ hdp => by omega)
          (fun j hj => hT6_implies_half_q j (by omega))
      let s_m := replayPrefix valid s_start act_m (winSumCut sumWin p m) hcut_m
      have hstart_m : sumStartPos pos₀ sumWin mergeWin d p m = pos_p + winSumCut sumWin p m := by
        unfold sumStartPos; omega
      have hWold_m1_eq : canonWold K_real L d p (m + 1) = (poolSize K_real (L p) m : ℝ) := by
        unfold canonWold
        have hnot1 : ¬ (m + 1 ≤ 1) := by omega
        simp [hnot1, hk_le]
      have hWold_m1_ge : (2 : ℝ) ^ 28 * K_real ≤ canonWold K_real L d p (m + 1) := by
        rw [hWold_m1_eq]
        have h1 := poolSize_ge K_real (L p) m
        have h2 := hL_pool m (mem_Icc.2 ⟨hm1, by omega⟩)
        nlinarith
      have hqm1_ge : (2 : ℝ) ^ 28 * K_real ≤ (poolSize K_real (L p) (m + 1) : ℝ) := by
        have h1 := poolSize_ge K_real (L p) (m + 1)
        have h2 := hL_pool (m + 1) (mem_Icc.2 ⟨by omega, by omega⟩)
        nlinarith
      have hs0_le_m : (canonB0 K_real (L p) : ℝ) ≤ 2 * (K_real / L p ^ 2) := by
        have h1 := canonB0_le K_real (L p) (by linarith) hLp_pos
        have h2 : (1 : ℝ) ≤ K_real / L p ^ 2 := (one_le_div (pow_pos hLp_pos 2)).2 hKL2
        linarith
      have hcut_step : (pos_p + winSumCut sumWin p m) + ((sumWin p m).cut + (sumWin p m).warm) ≤ n := by
        simp only [winSumCut] at hcut_k; omega
      have h2Mm_max : 2 * (2 ^ m * M_start) ≤ M_max := by
        have : 2 * (2 ^ m * M_start) = 2 ^ (m + 1) * M_start := by rw [pow_succ']; ring
        omega
      have hj_ub_m1 : ((m + 1 : ℕ) : ℝ) ≤ 3 * (Real.log (L p) / Real.log 2) + 1 := by
        have : ((m + 1 : ℕ) : ℝ) ≤ (d p : ℝ) := by exact_mod_cast hk_le
        linarith
      by_cases hpre : 2 ≤ p ∧ m + 1 = d p
      · obtain ⟨act_step, r_next, posSet_next, R_next, _, hM_nx, hr_nx, ⟨hRnx_nn, hRnx_rt⟩,
          ⟨hp_card, hp_mem, hact_nx_iff⟩, hx_nx, hocc_nx, hsmall_nx, hatom_nx, hpair_nx, hself_nx, hmerge_nx, hrow_nx⟩ :=
          canonical_step valid s_m (sumWin p m)
            r_m.out r_m.out ζ_prev x_m x_m zζ_prev hxm_eq hxm_eq hzζ_eq
            (L p) K_real n_real (canonWold K_real L d p (m + 1)) (canonB0 K_real (L p) : ℝ)
            (canonDold K_real L d p) (1e-3 / (L p * K_real)) B
            hcut_step (by omega) hj_ub_m1 hK hLp_ge hn hKL2 hB_pos hB_le
            hWold_m1_ge hqm1_ge (Nat.cast_nonneg _) hs0_le_m h2Mm_max hM_m hxm_props hxm_props hzζ_le
            (fun i hi => by rw [← hstart_m] at hi ⊢; exact hcost_s m (by omega) i hi)
            (fun i hi => by rw [← hstart_m] at hi ⊢; exact hfee_s m (by omega) i hi)
            (by rw [← hstart_m]; exact hwarm_s m (by omega))
            (by rw [hWold_m1_eq]; exact hsmall_m)
            (by rw [hWold_m1_eq]; exact hsmall_m)
            (by simpa using hself_m)
            (canonDold_pos K_real L d p (mem_Icc.1 hp).1 hK (fun i hi => hL_pos_all i (mem_Icc.2 ⟨(mem_Icc.1 hi).1, (mem_Icc.1 hi).2.trans (mem_Icc.1 hp).2⟩)))
            (by positivity) (hD_prev hpre.1)
            (h4qN_s m (by omega)) (hN_theta_s m (by omega)) (hN_err_s m (by omega)) (hN_ub_s m (by omega))
            (hT5_s m (by omega)) (hT6_s m (by omega))
            (by rw [hpre.2]; exact hT7_pre hpre.1 hpre.2)
        let act_full := appendAct (winSumCut sumWin p m) act_m act_step
        have happ := replayPrefix_append_val valid s_start act_m act_step
          (winSumCut sumWin p m) ((sumWin p m).cut + (sumWin p m).warm) hcut_m hcut_step hcut_k
        let posSets_new : ℕ → Finset ℕ := fun j => if j = m + 1 then posSet_next else posSets_m j
        let R_new : ℕ → ℝ := fun j => if j = m + 1 then R_next else R_m j
        have h2pow : 2 * (2 ^ m * M_start) = 2 ^ (m + 1) * M_start := by rw [pow_succ']; ring
        refine ⟨act_full, _, r_next, .next st_m r_next, posSets_new, R_new,
          replayPrefix_subset valid s_start act_full _ hcut_k,
          by dsimp only [act_full, winSumCut]; rw [← happ, ← h2pow]; exact hM_nx,
          hr_nx,
          by obtain ⟨xo, hxo1, hxo2⟩ := hx_nx
             exact ⟨xo, hxo1, fun a => ⟨by dsimp only [act_full, winSumCut]; rw [← happ]; exact (hxo2 a).1, (hxo2 a).2.1, by rw [← h2pow]; exact (hxo2 a).2.2⟩⟩,
          hocc_nx, hsmall_nx, hatom_nx, hpair_nx, hself_nx,
          fun _ hdp z => by
            rw [← hdp]
            exact (hmerge_nx z).trans (merge_proposal_cap_upgrade K_real (L p) (m + 1) (by linarith) hLp_pos (by omega)),
          fun j hj => by
            dsimp only [R_new]; split_ifs with hjm
            · exact hRnx_nn
            · exact hRm_nn j (mem_Icc.2 ⟨(mem_Icc.1 hj).1, by have := (mem_Icc.1 hj).2; omega⟩),
          ?_, ?_, ?_, ?_⟩
        · have hIcc : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
            ext x; simp only [mem_Icc, mem_insert]; omega
          rw [hIcc, sum_insert (by simp)]
          have hsum_prev : ∑ j ∈ Icc 1 m, R_new j = ∑ j ∈ Icc 1 m, R_m j :=
            sum_congr rfl (fun j hj => by
              dsimp only [R_new]
              have hne : j ≠ m + 1 := by have := (mem_Icc.1 hj).2; omega
              simp [hne])
          have hhead : R_new (m + 1) = R_next := by simp [R_new]
          rw [hhead, hsum_prev]
          have hsplit := routeOrdinaryLoss_append_split valid s_start s_m act_m act_step
            (winSumCut sumWin p m) ((sumWin p m).cut + (sumWin p m).warm) rfl hcut_m hcut_k rfl
          dsimp only [act_full, winSumCut]
          linarith
        · intro j hj
          dsimp only [posSets_new]
          by_cases hjm : j = m + 1
          · subst hjm; simp only [↓reduceIte, Nat.add_sub_cancel]
            exact ⟨hp_card, fun u hu => by rw [hstart_m]; exact hp_mem u hu⟩
          · simp only [hjm, ↓reduceIte]
            exact hpos_m_spec j (mem_Icc.2 ⟨(mem_Icc.1 hj).1, by have := (mem_Icc.1 hj).2; omega⟩)
        · intro u hu
          have hIcc : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
            ext x; simp only [mem_Icc, mem_insert]; omega
          have hbiU : (Icc 1 (m + 1)).biUnion posSets_new = posSet_next ∪ (Icc 1 m).biUnion posSets_m := by
            rw [hIcc, biUnion_insert]
            congr 1
            · simp [posSets_new]
            · apply biUnion_congr rfl
              intro j hj; have : j ≠ m + 1 := by have := (mem_Icc.1 hj).2; omega
              simp [posSets_new, this]
          rw [hbiU, mem_union]
          dsimp only [act_full, appendAct]
          by_cases hlt : u < winSumCut sumWin p m
          · simp only [hlt, ↓reduceIte]
            rw [hact_m_iff u hlt]
            constructor
            · exact Or.inr
            · rintro (hnext | hprev)
              · obtain ⟨i, hi, heq⟩ := hp_mem (pos_p + u) hnext
                omega
              · exact hprev
          · simp only [hlt, ↓reduceIte]
            have hu_sub : u - winSumCut sumWin p m < (sumWin p m).cut + (sumWin p m).warm := by
              simp only [winSumCut] at hu; omega
            have hiff := hact_nx_iff (u - winSumCut sumWin p m) hu_sub
            have hpos_add : (pos_p + winSumCut sumWin p m) + (u - winSumCut sumWin p m) = pos_p + u := by omega
            rw [hpos_add] at hiff
            rw [hiff]
            constructor
            · exact Or.inl
            · rintro (hnext | hprev)
              · exact hnext
              · obtain ⟨j, hj, huj⟩ := mem_biUnion.1 hprev
                obtain ⟨i, hi, heq⟩ := (hpos_m_spec j hj).2 (pos_p + u) huj
                have hgi : (sumWin p (j - 1)).gate i < (sumWin p (j - 1)).cut := (sumWin p (j - 1)).hgate i hi
                have hj_lt_m : j - 1 < m := by have := mem_Icc.1 hj; omega
                have hcut_le_m : winSumCut sumWin p (j - 1) + ((sumWin p (j - 1)).cut + (sumWin p (j - 1)).warm) ≤
                    winSumCut sumWin p m := by
                  have hmono : ∀ a b, a ≤ b → winSumCut sumWin p a ≤ winSumCut sumWin p b := by
                    intro a b hab; induction hab with
                    | refl => exact le_rfl
                    | @step b' _ ihb => simp only [winSumCut]; omega
                  simpa [winSumCut] using hmono (j - 1 + 1) m (by omega)
                unfold sumStartPos at heq
                omega
        · intro h hh96 z hz
          simp only [SumTrace.taggedRows, List.mem_cons] at hz
          rcases hz with rfl | hz_prev
          · dsimp only [R_new]; simp only [↓reduceIte]
            exact hrow_nx h hh96
          · have hprev := hrows_m (2 * h) (by omega) z hz_prev
            have hz_le : z.1 ≤ m := (st_m.tagged_exponent (2 * h) z.1 z.2 hz_prev).2.1
            have hne : z.1 ≠ m + 1 := by omega
            dsimp only [R_new]; simp only [hne, ↓reduceIte]
            exact hprev
      · obtain ⟨act_step, r_next, posSet_next, R_next, _, hM_nx, hr_nx, ⟨hRnx_nn, hRnx_rt⟩,
          ⟨hp_card, hp_mem, hact_nx_iff⟩, hx_nx, hocc_nx, hsmall_nx, hatom_nx, hpair_nx, hself_nx, _, hrow_nx⟩ :=
          canonical_step valid s_m (sumWin p m)
            r_m.out r_m.out trivialZeroLaw x_m x_m (fun _ => 0) hxm_eq hxm_eq (fun _ => rfl)
            (L p) K_real n_real (canonWold K_real L d p (m + 1)) (canonB0 K_real (L p) : ℝ) 1 1 B
            hcut_step (by omega) hj_ub_m1 hK hLp_ge hn hKL2 hB_pos hB_le
            hWold_m1_ge hqm1_ge (Nat.cast_nonneg _) hs0_le_m h2Mm_max hM_m hxm_props hxm_props (fun _ => Nat.zero_le _)
            (fun i hi => by rw [← hstart_m] at hi ⊢; exact hcost_s m (by omega) i hi)
            (fun i hi => by rw [← hstart_m] at hi ⊢; exact hfee_s m (by omega) i hi)
            (by rw [← hstart_m]; exact hwarm_s m (by omega))
            (by rw [hWold_m1_eq]; exact hsmall_m)
            (by rw [hWold_m1_eq]; exact hsmall_m)
            (by simpa using hself_m)
            (by norm_num) (by norm_num) trivialZeroLaw_atom_le_one
            (h4qN_s m (by omega)) (hN_theta_s m (by omega)) (hN_err_s m (by omega)) (hN_ub_s m (by omega))
            (hT5_s m (by omega)) (hT6_s m (by omega)) (hT6_implies_half_q m (by omega))
        let act_full := appendAct (winSumCut sumWin p m) act_m act_step
        have happ := replayPrefix_append_val valid s_start act_m act_step
          (winSumCut sumWin p m) ((sumWin p m).cut + (sumWin p m).warm) hcut_m hcut_step hcut_k
        let posSets_new : ℕ → Finset ℕ := fun j => if j = m + 1 then posSet_next else posSets_m j
        let R_new : ℕ → ℝ := fun j => if j = m + 1 then R_next else R_m j
        have h2pow : 2 * (2 ^ m * M_start) = 2 ^ (m + 1) * M_start := by rw [pow_succ']; ring
        refine ⟨act_full, _, r_next, .next st_m r_next, posSets_new, R_new,
          replayPrefix_subset valid s_start act_full _ hcut_k,
          by dsimp only [act_full, winSumCut]; rw [← happ, ← h2pow]; exact hM_nx,
          hr_nx,
          by obtain ⟨xo, hxo1, hxo2⟩ := hx_nx
             exact ⟨xo, hxo1, fun a => ⟨by dsimp only [act_full, winSumCut]; rw [← happ]; exact (hxo2 a).1, (hxo2 a).2.1, by rw [← h2pow]; exact (hxo2 a).2.2⟩⟩,
          hocc_nx, hsmall_nx, hatom_nx, hpair_nx, hself_nx,
          fun hp2 hdp => absurd ⟨hp2, hdp⟩ hpre,
          fun j hj => by
            dsimp only [R_new]; split_ifs with hjm
            · exact hRnx_nn
            · exact hRm_nn j (mem_Icc.2 ⟨(mem_Icc.1 hj).1, by have := (mem_Icc.1 hj).2; omega⟩),
          ?_, ?_, ?_, ?_⟩
        · have hIcc : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
            ext x; simp only [mem_Icc, mem_insert]; omega
          rw [hIcc, sum_insert (by simp)]
          have hsum_prev : ∑ j ∈ Icc 1 m, R_new j = ∑ j ∈ Icc 1 m, R_m j :=
            sum_congr rfl (fun j hj => by
              dsimp only [R_new]
              have hne : j ≠ m + 1 := by have := (mem_Icc.1 hj).2; omega
              simp [hne])
          have hhead : R_new (m + 1) = R_next := by simp [R_new]
          rw [hhead, hsum_prev]
          have hsplit := routeOrdinaryLoss_append_split valid s_start s_m act_m act_step
            (winSumCut sumWin p m) ((sumWin p m).cut + (sumWin p m).warm) rfl hcut_m hcut_k rfl
          dsimp only [act_full, winSumCut]
          linarith
        · intro j hj
          dsimp only [posSets_new]
          by_cases hjm : j = m + 1
          · subst hjm; simp only [↓reduceIte, Nat.add_sub_cancel]
            exact ⟨hp_card, fun u hu => by rw [hstart_m]; exact hp_mem u hu⟩
          · simp only [hjm, ↓reduceIte]
            exact hpos_m_spec j (mem_Icc.2 ⟨(mem_Icc.1 hj).1, by have := (mem_Icc.1 hj).2; omega⟩)
        · intro u hu
          have hIcc : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
            ext x; simp only [mem_Icc, mem_insert]; omega
          have hbiU : (Icc 1 (m + 1)).biUnion posSets_new = posSet_next ∪ (Icc 1 m).biUnion posSets_m := by
            rw [hIcc, biUnion_insert]
            congr 1
            · simp [posSets_new]
            · apply biUnion_congr rfl
              intro j hj; have : j ≠ m + 1 := by have := (mem_Icc.1 hj).2; omega
              simp [posSets_new, this]
          rw [hbiU, mem_union]
          dsimp only [act_full, appendAct]
          by_cases hlt : u < winSumCut sumWin p m
          · simp only [hlt, ↓reduceIte]
            rw [hact_m_iff u hlt]
            constructor
            · exact Or.inr
            · rintro (hnext | hprev)
              · obtain ⟨i, hi, heq⟩ := hp_mem (pos_p + u) hnext
                omega
              · exact hprev
          · simp only [hlt, ↓reduceIte]
            have hu_sub : u - winSumCut sumWin p m < (sumWin p m).cut + (sumWin p m).warm := by
              simp only [winSumCut] at hu; omega
            have hiff := hact_nx_iff (u - winSumCut sumWin p m) hu_sub
            have hpos_add : (pos_p + winSumCut sumWin p m) + (u - winSumCut sumWin p m) = pos_p + u := by omega
            rw [hpos_add] at hiff
            rw [hiff]
            constructor
            · exact Or.inl
            · rintro (hnext | hprev)
              · exact hnext
              · obtain ⟨j, hj, huj⟩ := mem_biUnion.1 hprev
                obtain ⟨i, hi, heq⟩ := (hpos_m_spec j hj).2 (pos_p + u) huj
                have hgi : (sumWin p (j - 1)).gate i < (sumWin p (j - 1)).cut := (sumWin p (j - 1)).hgate i hi
                have hj_lt_m : j - 1 < m := by have := mem_Icc.1 hj; omega
                have hcut_le_m : winSumCut sumWin p (j - 1) + ((sumWin p (j - 1)).cut + (sumWin p (j - 1)).warm) ≤
                    winSumCut sumWin p m := by
                  have hmono : ∀ a b, a ≤ b → winSumCut sumWin p a ≤ winSumCut sumWin p b := by
                    intro a b hab; induction hab with
                    | refl => exact le_rfl
                    | @step b' _ ihb => simp only [winSumCut]; omega
                  simpa [winSumCut] using hmono (j - 1 + 1) m (by omega)
                unfold sumStartPos at heq
                omega
        · intro h hh96 z hz
          simp only [SumTrace.taggedRows, List.mem_cons] at hz
          rcases hz with rfl | hz_prev
          · dsimp only [R_new]; simp only [↓reduceIte]
            exact hrow_nx h hh96
          · have hprev := hrows_m (2 * h) (by omega) z hz_prev
            have hz_le : z.1 ≤ m := (st_m.tagged_exponent (2 * h) z.1 z.2 hz_prev).2.1
            have hne : z.1 ≠ m + 1 := by omega
            dsimp only [R_new]; simp only [hne, ↓reduceIte]
            exact hprev

set_option maxHeartbeats 800000 in
/-- Unconditional sequential construction of `PreparationTrace (originalMixtures G) d cur_g r.out`
for `1 ≤ cur_g ≤ g`, wiring the true §4 merge cross-convolution bound (`common_merge_failure_bound`)
at every preparation `p ≥ 2`, the unified route action schedule `fullAct`, exact sampling-gate
sets `posSets`, and exact ordinary-loss domination. -/
theorem prep_trace_unconditional {K : Type} [Field K] [CharZero K]
    {P : Route K} {n bound pos₀ D M₀ M_max g cur_g : ℕ} (valid : P.Valid bound n) (s₀ : Reach P pos₀)
    (G : ℕ → Finset ℕ) (L : ℕ → ℝ) (d : ℕ → ℕ)
    (sumWin : ℕ → ℕ → GateWindow P n) (mergeWin : ℕ → GateWindow P n)
    (K_real n_real : ℝ) (B : ℝ≥0)
    (hcur1 : 1 ≤ cur_g) (hcur_le : cur_g ≤ g)
    (hd_pos : ∀ p ∈ Icc 1 g, 1 ≤ d p)
    (hK : 1 ≤ K_real) (hL_ge : ∀ i ∈ Icc 1 g, (2 : ℝ) ^ 20 ≤ L i) (hn : 256 ≤ n_real)
    (hscale : ∀ i, 1 ≤ i → i < g → (3 / 2 : ℝ) * L (i + 1) ≤ L i)
    (hB_pos : 0 < (B : ℝ)) (hB_le : (B : ℝ) ≤ 128 * K_real)
    (hKL2 : ∀ p ∈ Icc 1 g, L p ^ 2 ≤ K_real) (hKn : K_real ≤ n_real / logTwo n_real)
    (hL_pool : ∀ p ∈ Icc 1 g, ∀ j ∈ Icc 1 (d p + 1), (2 : ℝ) ^ 28 ≤ (L p) ^ (1 / (32 * Real.sqrt (j : ℝ))))
    (hG : ∀ i ∈ Icc 1 g, 0 < (G i).card)
    (hsize_lb : ∀ i ∈ Icc 1 g, L i * (n_real / logTwo n_real) / 2 ≤ ((G i).card : ℝ))
    (hsub : ∀ i ∈ Icc 1 g, G i ⊆ s₀.val)
    (hpos_G : ∀ i ∈ Icc 1 g, ∀ z ∈ G i, 0 < z ∧ z ≤ M₀)
    (hM₀_card : D ≤ (s₀.val.filter fun a => M₀ ≤ a).card)
    (hd_log : ∀ i ∈ Icc 1 g, (d i : ℝ) ≤ 3 * (Real.log (L i) / Real.log 2))
    (hM_bound_cur : 2 ^ prepScaleExp d cur_g * M₀ ≤ M_max)
    (hcut_cur : pos₀ + winPrepCut sumWin mergeWin d cur_g ≤ n)
    (hcost_s : ∀ p ∈ Icc 1 cur_g, ∀ j < d p, ∀ i,
      sumStartPos pos₀ sumWin mergeWin d p j + (sumWin p j).gate i < n →
        P.loss ⊤ (sumStartPos pos₀ sumWin mergeWin d p j + (sumWin p j).gate i) < D)
    (hfee_s : ∀ p ∈ Icc 1 cur_g, ∀ j < d p, ∀ i,
      sumStartPos pos₀ sumWin mergeWin d p j + (sumWin p j).gate i < n →
        (P.loss ⊤ (sumStartPos pos₀ sumWin mergeWin d p j + (sumWin p j).gate i) : ℝ) ≤ B)
    (hwarm_s : ∀ p ∈ Icc 1 cur_g, ∀ j < d p, ∃ G_w : Finset ℕ,
      (∀ i < (sumWin p j).warm, i ∈ G_w →
        P.loss ⊤ (sumStartPos pos₀ sumWin mergeWin d p j + (sumWin p j).cut + i) < D) ∧
      D ≤ ((range (sumWin p j).warm).filter fun i => i ∈ G_w).card)
    (h4qN_s : ∀ p ∈ Icc 1 cur_g, ∀ j < d p, 4 * poolSize K_real (L p) (j + 1) ≤ (sumWin p j).N)
    (hN_theta_s : ∀ p ∈ Icc 1 cur_g, ∀ j < d p,
      (1 / 1600 : ℝ) * thetaLevel K_real (L p) (canonWold K_real L d p (j + 1)) (j + 1) * L p * K_real /
        ((j + 1 : ℕ) : ℝ) ^ 2 ≤ ((sumWin p j).N : ℝ))
    (hN_err_s : ∀ p ∈ Icc 1 cur_g, ∀ j < d p, (2 : ℝ) ^ 16 * L p ^ 4 ≤ ((sumWin p j).N : ℝ))
    (hN_ub_s : ∀ p ∈ Icc 1 cur_g, ∀ j < d p,
      32 * L p ^ 4 * ((sumWin p j).N : ℝ) ≤ (poolSize K_real (L p) (j + 1) : ℝ) ^ 2)
    (hT5_s : ∀ p ∈ Icc 1 cur_g, ∀ j < d p,
      Real.log (80 * (poolSize K_real (L p) (j + 1) : ℝ) / n_real ^ (-12 : ℝ) + 1) ≤
        (poolSize K_real (L p) (j + 1) : ℝ) * (n_real ^ (-9 / 20 : ℝ)) ^ 2 / 8)
    (hT6_s : ∀ p ∈ Icc 1 cur_g, ∀ j < d p,
      Real.log (20 * (poolSize K_real (L p) (j + 1) : ℝ) * ((Icc 0 (4 * (M_max : ℤ))).card : ℝ) + 1) ≤
        (1e-3 : ℝ) ^ 2 * (poolSize K_real (L p) (j + 1) : ℝ) ^ 3 /
          (2 * L p ^ 2 * K_real ^ 2 * (canonBMult (2 * poolSize K_real (L p) (j + 1)) : ℝ) ^ 2))
    (hT7_pre : ∀ p ∈ Icc 2 cur_g,
      Real.log (20 * (poolSize K_real (L p) (d p) : ℝ) * ((Icc 0 (4 * (M_max : ℤ))).card : ℝ) + 1) ≤
        (poolSize K_real (L p) (d p) : ℝ) * (1e-3 / (L p * K_real)) ^ 2 /
          (2 * (canonDold K_real L d p) ^ 2))
    (hcost_m : ∀ p ∈ Icc 2 cur_g, ∀ i,
      mergeStartPos pos₀ sumWin mergeWin d p + (mergeWin p).gate i < n →
        P.loss ⊤ (mergeStartPos pos₀ sumWin mergeWin d p + (mergeWin p).gate i) < D)
    (hfee_m : ∀ p ∈ Icc 2 cur_g, ∀ i,
      mergeStartPos pos₀ sumWin mergeWin d p + (mergeWin p).gate i < n →
        (P.loss ⊤ (mergeStartPos pos₀ sumWin mergeWin d p + (mergeWin p).gate i) : ℝ) ≤ B)
    (hwarm_m : ∀ p ∈ Icc 2 cur_g, ∃ G_w : Finset ℕ,
      (∀ i < (mergeWin p).warm, i ∈ G_w →
        P.loss ⊤ (mergeStartPos pos₀ sumWin mergeWin d p + (mergeWin p).cut + i) < D) ∧
      D ≤ ((range (mergeWin p).warm).filter fun i => i ∈ G_w).card)
    (h4qN_m : ∀ p ∈ Icc 2 cur_g, 4 * poolSize K_real (L p) (d p + 1) ≤ (mergeWin p).N)
    (hN_theta_m : ∀ p ∈ Icc 2 cur_g,
      (1 / 1600 : ℝ) * thetaLevel K_real (L p) (canonWold K_real L d p (d p + 1)) (d p + 1) * L p * K_real /
        ((d p + 1 : ℕ) : ℝ) ^ 2 ≤ ((mergeWin p).N : ℝ))
    (hN_err_m : ∀ p ∈ Icc 2 cur_g, (2 : ℝ) ^ 16 * L p ^ 4 ≤ ((mergeWin p).N : ℝ))
    (hN_ub_m : ∀ p ∈ Icc 2 cur_g,
      32 * L p ^ 4 * ((mergeWin p).N : ℝ) ≤ (poolSize K_real (L p) (d p + 1) : ℝ) ^ 2)
    (hT5_m : ∀ p ∈ Icc 2 cur_g,
      Real.log (80 * (poolSize K_real (L p) (d p + 1) : ℝ) / n_real ^ (-12 : ℝ) + 1) ≤
        (poolSize K_real (L p) (d p + 1) : ℝ) * (n_real ^ (-9 / 20 : ℝ)) ^ 2 / 8)
    (hT6_m : ∀ p ∈ Icc 2 cur_g,
      Real.log (20 * (poolSize K_real (L p) (d p + 1) : ℝ) * ((Icc 0 (4 * (M_max : ℤ))).card : ℝ) + 1) ≤
        (1e-3 : ℝ) ^ 2 * (poolSize K_real (L p) (d p + 1) : ℝ) ^ 3 /
          (2 * L p ^ 2 * K_real ^ 2 * (canonBMult (2 * poolSize K_real (L p) (d p + 1)) : ℝ) ^ 2)) :
    ∃ (fullAct : ℕ → Option (ℕ × ℕ)) (M_law : Law) (r_cur : RetainedLevel M_law)
      (trace : PreparationTrace (originalMixtures G) d cur_g r_cur.out)
      (posSets : ℕ → ℕ → Finset ℕ) (R_fn : ℕ → ℕ → ℝ),
      let s_cur := replayPrefix valid s₀ fullAct (winPrepCut sumWin mergeWin d cur_g) hcut_cur
      let j_cur := if cur_g = 1 then d 1 else d cur_g + 1
      s₀.val ⊆ s_cur.val ∧
      D ≤ (s_cur.val.filter fun a => 2 ^ prepScaleExp d cur_g * M₀ ≤ a).card ∧
      (r_cur.S.card = poolSize K_real (L cur_g) j_cur ∧
        r_cur.T ≤ 2 * poolSize K_real (L cur_g) j_cur ∧
        r_cur.eps ≤ 1e-4) ∧
      (∃ x_out : r_cur.out.A → ℕ,
        (∀ a, r_cur.out.x a = (x_out a : ℤ)) ∧
        (∀ a, x_out a ∈ s_cur.val ∧ 0 < x_out a ∧ x_out a ≤ 2 ^ prepScaleExp d cur_g * M₀)) ∧
      (∀ b, canonB0 K_real (L cur_g) ≤ b → b ≤ max (canonB0 K_real (L cur_g)) (max D ⌈128 * K_real⌉₊) →
        ¬ ∃ J : Finset (Fin r_cur.T), J.card = 16 * b ∧ (J.image r_cur.sample).card ≤ b) ∧
      (∀ U : Finset ℤ, U.card < D →
        setMass r_cur.out.w r_cur.out.x U ≤
          16 * ((U.card : ℝ) + (canonB0 K_real (L cur_g) : ℝ)) / (poolSize K_real (L cur_g) j_cur : ℝ)) ∧
      (∀ z : ℤ, OriginalOuter.atom r_cur.out.w r_cur.out.x z ≤
        (canonBMult (2 * poolSize K_real (L cur_g) j_cur) : ℝ) / (poolSize K_real (L cur_g) j_cur : ℝ)) ∧
      (∀ z : ℤ, OriginalOuter.atom (prodWeight (prefixWeight : Fin r_cur.T → ℝ) prefixWeight)
        (fun ab => r_cur.sample ab.1 + r_cur.sample ab.2) z ≤ canonCap K_real (L cur_g) j_cur) ∧
      (∀ p ∈ Icc 1 cur_g, ∀ j ∈ Icc 1 (d p), 0 ≤ R_fn p j) ∧
      (∀ p ∈ Icc 2 cur_g, 0 ≤ R_fn p (d p + 1)) ∧
      ((∑ p ∈ Icc 1 cur_g, ((∑ j ∈ Icc 1 (d p), R_fn p j) + if 2 ≤ p then R_fn p (d p + 1) else 0)) ≤
        ∑ u ∈ (range (winPrepCut sumWin mergeWin d cur_g)).filter (fun u => fullAct u = none),
          routeOrdinaryLoss valid s₀ fullAct u) ∧
      (∀ p ∈ Icc 1 cur_g, ∀ j ∈ Icc 1 (d p),
        (posSets p j).card = poolSize K_real (L p) j ∧
        ∀ u ∈ posSets p j, ∃ i < (sumWin p (j - 1)).N,
          u = sumStartPos pos₀ sumWin mergeWin d p (j - 1) + (sumWin p (j - 1)).gate i) ∧
      (posSets 1 (d 1 + 1) = ∅) ∧
      (∀ p ∈ Icc 2 cur_g,
        (posSets p (d p + 1)).card = poolSize K_real (L p) (d p + 1) ∧
        ∀ u ∈ posSets p (d p + 1), ∃ i < (mergeWin p).N,
          u = mergeStartPos pos₀ sumWin mergeWin d p + (mergeWin p).gate i) ∧
      (∀ u < winPrepCut sumWin mergeWin d cur_g,
        (fullAct u).isSome = true ↔
          pos₀ + u ∈ (Icc 1 cur_g).biUnion (fun p => (Icc 1 (d p + 1)).biUnion (posSets p))) ∧
      (∀ h : ℕ, 96 ≤ 2 * h → ∀ tr ∈ trace.taggedRows h,
        tr.data.rel = n_real ^ (-1 / 5 : ℝ) ∧
        tr.data.err ≤ 2 * n_real ^ (-12 : ℝ) ∧
        tr.data.eps ≤
          102400 * ((tr.level : ℝ) ^ 2 * K_real /
            (thetaLevel K_real (L tr.prep) (canonWold K_real L d tr.prep tr.level) tr.level *
              L tr.prep * canonWold K_real L d tr.prep tr.level)) *
            (R_fn tr.prep tr.level / K_real ^ 2) +
          386 * (1 / (L tr.prep) ^ 2 + n_real ^ (-1 / 10 : ℝ))) := by
  induction cur_g with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      have h1_mem : 1 ∈ Icc 1 g := mem_Icc.2 ⟨le_rfl, hcur_le⟩
      have hd1_pos : 1 ≤ d 1 := hd_pos 1 h1_mem
      have hcut_1 : pos₀ + winSumCut sumWin 1 (d 1) ≤ n := by
        simpa [winPrepCut] using hcut_cur
      obtain ⟨act_1, _, r_1, st_1, posSets_1, R_1, hsub_1, hM_1, hr_1, hx_1,
        hocc_1, hsmall_1, hatom_1, hpair_1, _, _, hR1_nn, hR1_rt, hpos1_spec, hact1_iff, hrows_1⟩ :=
        sum_trace_unconditional valid s₀ s₀ G L d sumWin mergeWin
          trivialZeroLaw (fun _ => 0) (fun _ => rfl) (fun _ => Nat.zero_le _)
          K_real n_real B (fun hp2 => by omega)
          h1_mem hd1_pos le_rfl (by simp) Subset.rfl le_rfl
          (by simpa [prepScaleExp] using hM_bound_cur) hM₀_card hcut_1
          hK hL_ge hn hscale hB_pos hB_le (hKL2 1 h1_mem) hKn (hL_pool 1 h1_mem)
          hG hsize_lb hsub hpos_G (hd_log 1 h1_mem)
          (hcost_s 1 (mem_Icc.2 ⟨le_rfl, le_rfl⟩))
          (hfee_s 1 (mem_Icc.2 ⟨le_rfl, le_rfl⟩))
          (hwarm_s 1 (mem_Icc.2 ⟨le_rfl, le_rfl⟩))
          (h4qN_s 1 (mem_Icc.2 ⟨le_rfl, le_rfl⟩))
          (hN_theta_s 1 (mem_Icc.2 ⟨le_rfl, le_rfl⟩))
          (hN_err_s 1 (mem_Icc.2 ⟨le_rfl, le_rfl⟩))
          (hN_ub_s 1 (mem_Icc.2 ⟨le_rfl, le_rfl⟩))
          (hT5_s 1 (mem_Icc.2 ⟨le_rfl, le_rfl⟩))
          (hT6_s 1 (mem_Icc.2 ⟨le_rfl, le_rfl⟩))
          (fun hp2 _ => by omega)
      let posSets_fn : ℕ → ℕ → Finset ℕ := fun p j => if p = 1 ∧ j ≤ d 1 then posSets_1 j else ∅
      let R_fn : ℕ → ℕ → ℝ := fun p j => if p = 1 ∧ j ≤ d 1 then R_1 j else 0
      refine ⟨act_1, _, r_1, .first st_1, posSets_fn, R_fn,
        hsub_1, by dsimp only [prepScaleExp, winPrepCut]; exact hM_1,
        by simpa using hr_1, by dsimp only [prepScaleExp, winPrepCut]; exact hx_1,
        hocc_1, by simpa using hsmall_1, by simpa using hatom_1, by simpa using hpair_1,
        fun p hp j hj => by
          have hp1 : p = 1 := by have := mem_Icc.1 hp; omega
          subst hp1; dsimp only [R_fn]; simp [(mem_Icc.1 hj).2, hR1_nn j hj],
        fun p hp => by have := mem_Icc.1 hp; omega,
        ?_, ?_, ?_, fun p hp => by have := mem_Icc.1 hp; omega, ?_, ?_⟩
      · simp only [Icc_self, sum_singleton, show ¬ (2 ≤ 1) by omega, ↓reduceIte, add_zero]
        have hsum_eq : ∑ j ∈ Icc 1 (d 1), R_fn 1 j = ∑ j ∈ Icc 1 (d 1), R_1 j :=
          sum_congr rfl (fun j hj => by dsimp only [R_fn]; simp [(mem_Icc.1 hj).2])
        rw [hsum_eq]
        simpa [winPrepCut] using hR1_rt
      · intro p hp j hj
        have hp1 : p = 1 := by have := mem_Icc.1 hp; omega
        subst hp1; dsimp only [posSets_fn]; simp only [true_and, (mem_Icc.1 hj).2, ↓reduceIte]
        exact hpos1_spec j hj
      · dsimp only [posSets_fn]; simp
      · intro u hu
        simp only [winPrepCut] at hu
        rw [hact1_iff u hu]
        simp only [Icc_self, singleton_biUnion]
        have hbiU : (Icc 1 (d 1 + 1)).biUnion (posSets_fn 1) = (Icc 1 (d 1)).biUnion posSets_1 := by
          have hIcc : Icc 1 (d 1 + 1) = insert (d 1 + 1) (Icc 1 (d 1)) := by
            ext x; simp only [mem_Icc, mem_insert]; omega
          rw [hIcc, biUnion_insert]
          have h0 : posSets_fn 1 (d 1 + 1) = ∅ := by dsimp only [posSets_fn]; simp
          rw [h0, empty_union]
          apply biUnion_congr rfl
          intro j hj; dsimp only [posSets_fn]; simp [(mem_Icc.1 hj).2]
        rw [hbiU]
      · intro h hh96 tr htr
        simp only [PreparationTrace.taggedRows, List.mem_map] at htr
        obtain ⟨z, hz, rfl⟩ := htr
        have hz_le : z.1 ≤ d 1 := (st_1.tagged_exponent h z.1 z.2 hz).2.1
        dsimp only [R_fn]; simp only [true_and, hz_le, ↓reduceIte]
        exact hrows_1 h hh96 z hz
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hcut_eq : winPrepCut sumWin mergeWin d (k + 1) =
          winPrepCut sumWin mergeWin d k + winSumCut sumWin (k + 1) (d (k + 1)) +
          ((mergeWin (k + 1)).cut + (mergeWin (k + 1)).warm) := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0; rfl
      have hexp_eq : prepScaleExp d (k + 1) = prepScaleExp d k + d (k + 1) + 1 := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0; rfl
      have hcut_prev : pos₀ + winPrepCut sumWin mergeWin d k ≤ n := by omega
      have hM_bound_prev : 2 ^ prepScaleExp d k * M₀ ≤ M_max := by
        have : 2 ^ prepScaleExp d k ≤ 2 ^ prepScaleExp d (k + 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        nlinarith
      obtain ⟨act_prev, _, r_prev, trace_prev, posSets_prev, R_prev, hsub_prev, hM_prev, _,
        ⟨x_prev, hxprev_eq, hxprev_props⟩, _, hsmall_prev, hatom_prev, _,
        hRprev_s_nn, hRprev_m_nn, hRprev_rt, hpos_prev_s, hpos_prev_1, hpos_prev_m,
        hact_prev_iff, hrows_prev⟩ :=
        ih hk1 (by omega) hM_bound_prev hcut_prev
          (fun p hp => hcost_s p (mem_Icc.2 ⟨(mem_Icc.1 hp).1, (mem_Icc.1 hp).2.trans (Nat.le_succ k)⟩))
          (fun p hp => hfee_s p (mem_Icc.2 ⟨(mem_Icc.1 hp).1, (mem_Icc.1 hp).2.trans (Nat.le_succ k)⟩))
          (fun p hp => hwarm_s p (mem_Icc.2 ⟨(mem_Icc.1 hp).1, (mem_Icc.1 hp).2.trans (Nat.le_succ k)⟩))
          (fun p hp => h4qN_s p (mem_Icc.2 ⟨(mem_Icc.1 hp).1, (mem_Icc.1 hp).2.trans (Nat.le_succ k)⟩))
          (fun p hp => hN_theta_s p (mem_Icc.2 ⟨(mem_Icc.1 hp).1, (mem_Icc.1 hp).2.trans (Nat.le_succ k)⟩))
          (fun p hp => hN_err_s p (mem_Icc.2 ⟨(mem_Icc.1 hp).1, (mem_Icc.1 hp).2.trans (Nat.le_succ k)⟩))
          (fun p hp => hN_ub_s p (mem_Icc.2 ⟨(mem_Icc.1 hp).1, (mem_Icc.1 hp).2.trans (Nat.le_succ k)⟩))
          (fun p hp => hT5_s p (mem_Icc.2 ⟨(mem_Icc.1 hp).1, (mem_Icc.1 hp).2.trans (Nat.le_succ k)⟩))
          (fun p hp => hT6_s p (mem_Icc.2 ⟨(mem_Icc.1 hp).1, (mem_Icc.1 hp).2.trans (Nat.le_succ k)⟩))
          (fun p hp => hT7_pre p (mem_Icc.2 ⟨(mem_Icc.1 hp).1, (mem_Icc.1 hp).2.trans (Nat.le_succ k)⟩))
          (fun p hp => hcost_m p (mem_Icc.2 ⟨(mem_Icc.1 hp).1, (mem_Icc.1 hp).2.trans (Nat.le_succ k)⟩))
          (fun p hp => hfee_m p (mem_Icc.2 ⟨(mem_Icc.1 hp).1, (mem_Icc.1 hp).2.trans (Nat.le_succ k)⟩))
          (fun p hp => hwarm_m p (mem_Icc.2 ⟨(mem_Icc.1 hp).1, (mem_Icc.1 hp).2.trans (Nat.le_succ k)⟩))
          (fun p hp => h4qN_m p (mem_Icc.2 ⟨(mem_Icc.1 hp).1, (mem_Icc.1 hp).2.trans (Nat.le_succ k)⟩))
          (fun p hp => hN_theta_m p (mem_Icc.2 ⟨(mem_Icc.1 hp).1, (mem_Icc.1 hp).2.trans (Nat.le_succ k)⟩))
          (fun p hp => hN_err_m p (mem_Icc.2 ⟨(mem_Icc.1 hp).1, (mem_Icc.1 hp).2.trans (Nat.le_succ k)⟩))
          (fun p hp => hN_ub_m p (mem_Icc.2 ⟨(mem_Icc.1 hp).1, (mem_Icc.1 hp).2.trans (Nat.le_succ k)⟩))
          (fun p hp => hT5_m p (mem_Icc.2 ⟨(mem_Icc.1 hp).1, (mem_Icc.1 hp).2.trans (Nat.le_succ k)⟩))
          (fun p hp => hT6_m p (mem_Icc.2 ⟨(mem_Icc.1 hp).1, (mem_Icc.1 hp).2.trans (Nat.le_succ k)⟩))
      let s_prev := replayPrefix valid s₀ act_prev (winPrepCut sumWin mergeWin d k) hcut_prev
      have hkp1_mem : k + 1 ∈ Icc 1 g := mem_Icc.2 ⟨by omega, hcur_le⟩
      have hkp1_mem_cur : k + 1 ∈ Icc 1 (k + 1) := mem_Icc.2 ⟨by omega, le_rfl⟩
      have hkp1_mem2 : k + 1 ∈ Icc 2 (k + 1) := mem_Icc.2 ⟨by omega, le_rfl⟩
      have hDold_eq : canonDold K_real L d (k + 1) =
          (canonBMult (2 * poolSize K_real (L k) (if k = 1 then d 1 else d k + 1)) : ℝ) /
            (poolSize K_real (L k) (if k = 1 then d 1 else d k + 1) : ℝ) := by
        unfold canonDold
        have hnot1 : ¬ (k + 1 ≤ 1) := by omega
        have hiff : (k + 1 = 2) ↔ (k = 1) := by omega
        simp [hnot1, hiff]
      have hcut_sum : (pos₀ + winPrepCut sumWin mergeWin d k) + winSumCut sumWin (k + 1) (d (k + 1)) ≤ n := by omega
      have hM_sum_max : 2 ^ d (k + 1) * (2 ^ prepScaleExp d k * M₀) ≤ M_max := by
        have h1 : 2 ^ d (k + 1) * (2 ^ prepScaleExp d k * M₀) = 2 ^ (prepScaleExp d k + d (k + 1)) * M₀ := by
          rw [pow_add]; ring
        have h2 : 2 ^ (prepScaleExp d k + d (k + 1)) ≤ 2 ^ prepScaleExp d (k + 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        nlinarith
      obtain ⟨act_sum, _, r_sum, st_now, posSets_now, R_now, hsub_sum, hM_sum, _,
        ⟨x_sum, hxsum_eq, hxsum_props⟩, _, hsmall_sum, _, _, _, hmerge_cap_now,
        hRnow_nn, hRnow_rt, hpos_now_spec, hact_now_iff, hrows_now⟩ :=
        sum_trace_unconditional valid s₀ s_prev G L d sumWin mergeWin
          r_prev.out x_prev hxprev_eq (fun c => (hxprev_props c).2.2.trans hM_bound_prev)
          K_real n_real B
          (fun _ z => by rw [hDold_eq]; exact hatom_prev z)
          hkp1_mem (hd_pos (k + 1) hkp1_mem) le_rfl
          (by
            have hnot1 : ¬ (k + 1 ≤ 1) := by omega
            simp only [hnot1, ↓reduceIte, Nat.add_sub_cancel])
          hsub_prev (Nat.le_mul_of_pos_left M₀ (by positivity)) hM_sum_max hM_prev hcut_sum
          hK hL_ge hn hscale hB_pos hB_le (hKL2 (k + 1) hkp1_mem) hKn (hL_pool (k + 1) hkp1_mem)
          hG hsize_lb hsub hpos_G (hd_log (k + 1) hkp1_mem)
          (hcost_s (k + 1) hkp1_mem_cur)
          (hfee_s (k + 1) hkp1_mem_cur)
          (hwarm_s (k + 1) hkp1_mem_cur)
          (h4qN_s (k + 1) hkp1_mem_cur)
          (hN_theta_s (k + 1) hkp1_mem_cur)
          (hN_err_s (k + 1) hkp1_mem_cur)
          (hN_ub_s (k + 1) hkp1_mem_cur)
          (hT5_s (k + 1) hkp1_mem_cur)
          (hT6_s (k + 1) hkp1_mem_cur)
          (fun _ _ => hT7_pre (k + 1) hkp1_mem2)
      let act_pre_m := appendAct (winPrepCut sumWin mergeWin d k) act_prev act_sum
      have hcut_pre_m : pos₀ + (winPrepCut sumWin mergeWin d k + winSumCut sumWin (k + 1) (d (k + 1))) ≤ n := by omega
      have happ_pre_m := replayPrefix_append_val valid s₀ act_prev act_sum
        (winPrepCut sumWin mergeWin d k) (winSumCut sumWin (k + 1) (d (k + 1)))
        hcut_prev hcut_sum hcut_pre_m
      let s_pre_m := replayPrefix valid s₀ act_pre_m
        (winPrepCut sumWin mergeWin d k + winSumCut sumWin (k + 1) (d (k + 1))) hcut_pre_m
      have hs_prev_sub_prem : s_prev.val ⊆ s_pre_m.val := by
        rw [← happ_pre_m]; exact hsub_sum
      have hmerge_pos_eq : mergeStartPos pos₀ sumWin mergeWin d (k + 1) =
          pos₀ + (winPrepCut sumWin mergeWin d k + winSumCut sumWin (k + 1) (d (k + 1))) := by
        unfold mergeStartPos; simp; omega
      have hWold_merge_eq : canonWold K_real L d (k + 1) (d (k + 1) + 1) =
          min (poolSize K_real (L (k + 1)) (d (k + 1)) : ℝ)
            (poolSize K_real (L k) (if k = 1 then d 1 else d k + 1) : ℝ) := by
        unfold canonWold
        have hd_pos_k1 := hd_pos (k + 1) hkp1_mem
        have h1 : ¬ (d (k + 1) + 1 ≤ 1) := by omega
        have h2 : ¬ (d (k + 1) + 1 ≤ d (k + 1)) := by omega
        have h3 : ¬ (k + 1 ≤ 1) := by omega
        have h4 : (k + 1 = 2) ↔ (k = 1) := by omega
        simp [h1, h2, h3, h4]
      have hk_mem_g : k ∈ Icc 1 g := mem_Icc.2 ⟨hk1, by omega⟩
      have hWold_merge_ge : (2 : ℝ) ^ 28 * K_real ≤ canonWold K_real L d (k + 1) (d (k + 1) + 1) := by
        rw [hWold_merge_eq]
        apply le_min
        · have h1 := poolSize_ge K_real (L (k + 1)) (d (k + 1))
          have h2 := hL_pool (k + 1) hkp1_mem (d (k + 1)) (mem_Icc.2 ⟨hd_pos (k + 1) hkp1_mem, by omega⟩)
          nlinarith
        · set j_prev := if k = 1 then d 1 else d k + 1
          have hj_mem : j_prev ∈ Icc 1 (d k + 1) := by
            dsimp only [j_prev]; split_ifs with hk1_eq
            · subst hk1_eq; exact mem_Icc.2 ⟨hd_pos 1 (mem_Icc.2 ⟨le_rfl, by omega⟩), by omega⟩
            · exact mem_Icc.2 ⟨by omega, le_rfl⟩
          have h1 := poolSize_ge K_real (L k) j_prev
          have h2 := hL_pool k hk_mem_g j_prev hj_mem
          nlinarith
      have hq_merge_ge : (2 : ℝ) ^ 28 * K_real ≤ (poolSize K_real (L (k + 1)) (d (k + 1) + 1) : ℝ) := by
        have h1 := poolSize_ge K_real (L (k + 1)) (d (k + 1) + 1)
        have h2 := hL_pool (k + 1) hkp1_mem (d (k + 1) + 1) (mem_Icc.2 ⟨by omega, le_rfl⟩)
        nlinarith
      have hL_pos_all : ∀ i ∈ Icc 1 g, 0 < L i := fun i hi =>
        (by positivity : (0 : ℝ) < (2 : ℝ) ^ 20).trans_le (hL_ge i hi)
      have hLk1_pos := hL_pos_all (k + 1) hkp1_mem
      have hLk1_1 : 1 ≤ L (k + 1) := (by norm_num : (1 : ℝ) ≤ (2 : ℝ) ^ 20).trans (hL_ge (k + 1) hkp1_mem)
      have hs0_merge_le : (canonB0 K_real (L (k + 1)) : ℝ) ≤ 2 * (K_real / L (k + 1) ^ 2) := by
        have h1 := canonB0_le K_real (L (k + 1)) (by linarith) hLk1_pos
        have h2 : (1 : ℝ) ≤ K_real / L (k + 1) ^ 2 := (one_le_div (pow_pos hLk1_pos 2)).2 (hKL2 (k + 1) hkp1_mem)
        linarith
      have hsmall_merge_1 : ∀ U : Finset ℤ, U.card < D →
          setMass r_sum.out.w r_sum.out.x U ≤
            16 * ((U.card : ℝ) + (canonB0 K_real (L (k + 1)) : ℝ)) /
              canonWold K_real L d (k + 1) (d (k + 1) + 1) := by
        intro U hU
        refine (hsmall_sum U hU).trans ?_
        rw [hWold_merge_eq]
        exact div_le_div_of_nonneg_left (by positivity) (by linarith) (min_le_left _ _)
      have hsmall_merge_2 : ∀ U : Finset ℤ, U.card < D →
          setMass r_prev.out.w r_prev.out.x U ≤
            16 * ((U.card : ℝ) + (canonB0 K_real (L (k + 1)) : ℝ)) /
              canonWold K_real L d (k + 1) (d (k + 1) + 1) := by
        intro U hU
        have hL_le : L (k + 1) ≤ L k := by
          have hst := hscale k hk1 (by omega); linarith
        have hb0_le : (canonB0 K_real (L k) : ℝ) ≤ (canonB0 K_real (L (k + 1)) : ℝ) :=
          Nat.cast_le.2 (canonB0_antitone K_real (L (k + 1)) (L k) (by linarith) hLk1_pos hL_le)
        refine (hsmall_prev U hU).trans ?_
        rw [hWold_merge_eq]
        have h1 : 16 * ((U.card : ℝ) + (canonB0 K_real (L k) : ℝ)) ≤
            16 * ((U.card : ℝ) + (canonB0 K_real (L (k + 1)) : ℝ)) := by linarith
        have hq_prev_pos : (0 : ℝ) < (poolSize K_real (L k) (if k = 1 then d 1 else d k + 1) : ℝ) := by
          have hmin_pos : 0 < min (poolSize K_real (L (k + 1)) (d (k + 1)) : ℝ)
              (poolSize K_real (L k) (if k = 1 then d 1 else d k + 1) : ℝ) := by
            rw [← hWold_merge_eq]; linarith
          exact hmin_pos.trans_le (min_le_right _ _)
        exact (div_le_div_of_nonneg_right h1 hq_prev_pos.le).trans
          (div_le_div_of_nonneg_left (by positivity) (by rw [← hWold_merge_eq]; linarith) (min_le_right _ _))
      have hcut_m_step : (pos₀ + (winPrepCut sumWin mergeWin d k + winSumCut sumWin (k + 1) (d (k + 1)))) +
          ((mergeWin (k + 1)).cut + (mergeWin (k + 1)).warm) ≤ n := by omega
      have h2M_merge_max : 2 * (2 ^ d (k + 1) * (2 ^ prepScaleExp d k * M₀)) ≤ M_max := by
        have : 2 * (2 ^ d (k + 1) * (2 ^ prepScaleExp d k * M₀)) = 2 ^ prepScaleExp d (k + 1) * M₀ := by
          rw [hexp_eq, pow_add, pow_add, pow_one]; ring
        omega
      have hT6_m_half :
          Real.log (20 * (poolSize K_real (L (k + 1)) (d (k + 1) + 1) : ℝ) *
            ((Icc 0 (4 * (M_max : ℤ))).card : ℝ) + 1) ≤
          (poolSize K_real (L (k + 1)) (d (k + 1) + 1) : ℝ) * (1 : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2) := by
        refine (hT6_m (k + 1) hkp1_mem2).trans ?_
        set q := poolSize K_real (L (k + 1)) (d (k + 1) + 1)
        have hps_le : (q : ℝ) ≤ 2 * K_real * L (k + 1) := by
          have h1 := poolSize_le_base K_real (L (k + 1)) (d (k + 1) + 1) hK hLk1_1 (by omega)
          have h2 : (L (k + 1)) ^ (1 / 32 : ℝ) ≤ L (k + 1) := by
            calc
              (L (k + 1)) ^ (1 / 32 : ℝ) ≤ (L (k + 1)) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hLk1_1 (by norm_num)
              _ = L (k + 1) := Real.rpow_one _
          nlinarith
        have hq_sq : (q : ℝ) ^ 2 ≤ 4 * L (k + 1) ^ 2 * K_real ^ 2 := by
          have : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
          nlinarith
        have hbm10 : (10 : ℝ) ≤ (canonBMult (2 * q) : ℝ) := by exact_mod_cast canonBMult_ge_ten (2 * q)
        have hbm_sq : (100 : ℝ) ≤ (canonBMult (2 * q) : ℝ) ^ 2 := by nlinarith
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        simp only [one_pow, mul_one]
        have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
        have hLK_sq_nn : 0 ≤ L (k + 1) ^ 2 * K_real ^ 2 := by positivity
        have h1e6 : (1e-3 : ℝ) ^ 2 * (q : ℝ) ^ 2 ≤ L (k + 1) ^ 2 * K_real ^ 2 * (canonBMult (2 * q) : ℝ) ^ 2 := by
          have h4 : (1e-3 : ℝ) ^ 2 * (q : ℝ) ^ 2 ≤ 4e-6 * (L (k + 1) ^ 2 * K_real ^ 2) := by nlinarith
          have h100 : 4e-6 * (L (k + 1) ^ 2 * K_real ^ 2) ≤ (L (k + 1) ^ 2 * K_real ^ 2) * (canonBMult (2 * q) : ℝ) ^ 2 := by
            calc 4e-6 * (L (k + 1) ^ 2 * K_real ^ 2) ≤ 100 * (L (k + 1) ^ 2 * K_real ^ 2) := by nlinarith
              _ = (L (k + 1) ^ 2 * K_real ^ 2) * 100 := by ring
              _ ≤ (L (k + 1) ^ 2 * K_real ^ 2) * (canonBMult (2 * q) : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hbm_sq hLK_sq_nn
          exact h4.trans h100
        calc (1e-3 : ℝ) ^ 2 * (q : ℝ) ^ 3 * 2 = 2 * (q : ℝ) * ((1e-3 : ℝ) ^ 2 * (q : ℝ) ^ 2) := by ring
          _ ≤ 2 * (q : ℝ) * (L (k + 1) ^ 2 * K_real ^ 2 * (canonBMult (2 * q) : ℝ) ^ 2) := mul_le_mul_of_nonneg_left h1e6 (by positivity)
          _ = (q : ℝ) * (2 * L (k + 1) ^ 2 * K_real ^ 2 * (canonBMult (2 * q) : ℝ) ^ 2) := by ring
      obtain ⟨act_m, r_merge, posSet_m, R_m, _, hM_merge, hr_merge, ⟨hRm_nn, hRm_rt⟩,
        ⟨hpm_card, hpm_mem, hact_m_iff⟩, hx_merge, hocc_merge, hsmall_merge, hatom_merge,
        hpair_merge, _, _, hrow_merge⟩ :=
        canonical_step valid s_pre_m (mergeWin (k + 1))
          r_sum.out r_prev.out trivialZeroLaw x_sum x_prev (fun _ => 0)
          hxsum_eq hxprev_eq (fun _ => rfl)
          (L (k + 1)) K_real n_real (canonWold K_real L d (k + 1) (d (k + 1) + 1))
          (canonB0 K_real (L (k + 1)) : ℝ) 1 1 B
          hcut_m_step (by omega) (by push_cast; linarith [hd_log (k + 1) hkp1_mem])
          hK (hL_ge (k + 1) hkp1_mem) hn (hKL2 (k + 1) hkp1_mem) hB_pos hB_le
          hWold_merge_ge hq_merge_ge (Nat.cast_nonneg _) hs0_merge_le h2M_merge_max
          (by rw [← happ_pre_m]; exact hM_sum)
          (fun a => ⟨by rw [← happ_pre_m]; exact (hxsum_props a).1, (hxsum_props a).2.1, (hxsum_props a).2.2⟩)
          (fun b => ⟨hs_prev_sub_prem (hxprev_props b).1, (hxprev_props b).2.1,
            (hxprev_props b).2.2.trans (Nat.le_mul_of_pos_left _ (by positivity))⟩)
          (fun _ => Nat.zero_le _)
          (fun i hi => by rw [← hmerge_pos_eq] at hi ⊢; exact hcost_m (k + 1) hkp1_mem2 i hi)
          (fun i hi => by rw [← hmerge_pos_eq] at hi ⊢; exact hfee_m (k + 1) hkp1_mem2 i hi)
          (by rw [← hmerge_pos_eq]; exact hwarm_m (k + 1) hkp1_mem2)
          hsmall_merge_1 hsmall_merge_2
          (by simpa using hmerge_cap_now (by omega) rfl)
          (by norm_num) (by norm_num) trivialZeroLaw_atom_le_one
          (h4qN_m (k + 1) hkp1_mem2) (hN_theta_m (k + 1) hkp1_mem2)
          (hN_err_m (k + 1) hkp1_mem2) (hN_ub_m (k + 1) hkp1_mem2)
          (hT5_m (k + 1) hkp1_mem2) (hT6_m (k + 1) hkp1_mem2) hT6_m_half
      let len_pre := winPrepCut sumWin mergeWin d k + winSumCut sumWin (k + 1) (d (k + 1))
      let len_m := (mergeWin (k + 1)).cut + (mergeWin (k + 1)).warm
      let fullAct := appendAct len_pre act_pre_m act_m
      have hcut_tot_eq : len_pre + len_m = winPrepCut sumWin mergeWin d (k + 1) := by
        dsimp only [len_pre, len_m]; omega
      have hcut_12 : pos₀ + (len_pre + len_m) ≤ n := by omega
      have happ_final := replayPrefix_append_val valid s₀ act_pre_m act_m len_pre len_m
        hcut_pre_m hcut_m_step hcut_12
      have hval_final : (replayPrefix valid s_pre_m act_m len_m hcut_m_step).val =
          (replayPrefix valid s₀ fullAct (winPrepCut sumWin mergeWin d (k + 1)) hcut_cur).val := by
        rw [happ_final]
        exact replayPrefix_congr_len valid s₀ fullAct hcut_tot_eq hcut_12 hcut_cur
      have hscale_mul : 2 * (2 ^ d (k + 1) * (2 ^ prepScaleExp d k * M₀)) =
          2 ^ prepScaleExp d (k + 1) * M₀ := by
        rw [hexp_eq, pow_add, pow_add, pow_one]; ring
      let posSets_all : ℕ → ℕ → Finset ℕ := fun p j =>
        if p = k + 1 then
          if j ≤ d (k + 1) then posSets_now j else if j = d (k + 1) + 1 then posSet_m else ∅
        else posSets_prev p j
      let R_all : ℕ → ℕ → ℝ := fun p j =>
        if p = k + 1 then
          if j ≤ d (k + 1) then R_now j else if j = d (k + 1) + 1 then R_m else 0
        else R_prev p j
      have hne_k1_1 : k + 1 ≠ 1 := by omega
      refine ⟨fullAct, _, r_merge, .next trace_prev st_now r_merge, posSets_all, R_all,
        replayPrefix_subset valid s₀ fullAct _ hcut_cur,
        by rw [← hval_final, ← hscale_mul]; exact hM_merge,
        by simpa [hk0] using hr_merge,
        by obtain ⟨xo, hxo1, hxo2⟩ := hx_merge
           exact ⟨xo, hxo1, fun a => ⟨by rw [← hval_final]; exact (hxo2 a).1, (hxo2 a).2.1,
             by rw [← hscale_mul]; exact (hxo2 a).2.2⟩⟩,
        hocc_merge,
        by simpa [hk0] using hsmall_merge,
        by simpa [hk0] using hatom_merge,
        by simpa [hk0] using hpair_merge,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro p hp j hj
        dsimp only [R_all]
        by_cases hpk : p = k + 1
        · subst hpk; simp [(mem_Icc.1 hj).2, hRnow_nn j hj]
        · simp [hpk, hRprev_s_nn p (mem_Icc.2 ⟨(mem_Icc.1 hp).1, by have := (mem_Icc.1 hp).2; omega⟩) j hj]
      · intro p hp
        dsimp only [R_all]
        by_cases hpk : p = k + 1
        · subst hpk; have : ¬ (d (k + 1) + 1 ≤ d (k + 1)) := by omega
          simp [this, hRm_nn]
        · simp [hpk, hRprev_m_nn p (mem_Icc.2 ⟨(mem_Icc.1 hp).1, by have := (mem_Icc.1 hp).2; omega⟩)]
      · have hIcc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        rw [hIcc, sum_insert (by simp)]
        have h2k1 : 2 ≤ k + 1 := by omega
        simp only [h2k1, ↓reduceIte]
        have hhead_s : ∑ j ∈ Icc 1 (d (k + 1)), R_all (k + 1) j = ∑ j ∈ Icc 1 (d (k + 1)), R_now j :=
          sum_congr rfl (fun j hj => by dsimp only [R_all]; simp [(mem_Icc.1 hj).2])
        have hhead_m : R_all (k + 1) (d (k + 1) + 1) = R_m := by
          dsimp only [R_all]
          have hnot : ¬ (d (k + 1) + 1 ≤ d (k + 1)) := by omega
          simp [hnot]
        have htail : (∑ p ∈ Icc 1 k, ((∑ j ∈ Icc 1 (d p), R_all p j) + if 2 ≤ p then R_all p (d p + 1) else 0)) =
            (∑ p ∈ Icc 1 k, ((∑ j ∈ Icc 1 (d p), R_prev p j) + if 2 ≤ p then R_prev p (d p + 1) else 0)) := by
          apply sum_congr rfl; intro p hp
          have hne : p ≠ k + 1 := by have := (mem_Icc.1 hp).2; omega
          have hs : ∑ j ∈ Icc 1 (d p), R_all p j = ∑ j ∈ Icc 1 (d p), R_prev p j :=
            sum_congr rfl (fun j _ => by dsimp only [R_all]; simp [hne])
          rw [hs]; dsimp only [R_all]; simp [hne]
        rw [hhead_s, hhead_m, htail]
        have hsplit1 := routeOrdinaryLoss_append_split valid s₀ s_prev act_prev act_sum
          (winPrepCut sumWin mergeWin d k) (winSumCut sumWin (k + 1) (d (k + 1)))
          rfl hcut_prev hcut_pre_m rfl
        have hsplit2 := routeOrdinaryLoss_append_split valid s₀ s_pre_m act_pre_m act_m
          len_pre len_m rfl hcut_pre_m hcut_12 rfl
        have hrhs_eq : ∑ u ∈ (range (len_pre + len_m)).filter (fun u => fullAct u = none),
            routeOrdinaryLoss valid s₀ fullAct u =
            ∑ u ∈ (range (winPrepCut sumWin mergeWin d (k + 1))).filter (fun u => fullAct u = none),
            routeOrdinaryLoss valid s₀ fullAct u := by
          rw [hcut_tot_eq]
        dsimp only [act_pre_m, fullAct, len_pre] at hsplit1 hsplit2 hrhs_eq ⊢
        linarith
      · intro p hp j hj
        dsimp only [posSets_all]
        by_cases hpk : p = k + 1
        · subst hpk; simp only [↓reduceIte, (mem_Icc.1 hj).2]
          exact hpos_now_spec j hj
        · simp only [hpk, ↓reduceIte]
          exact hpos_prev_s p (mem_Icc.2 ⟨(mem_Icc.1 hp).1, by have := (mem_Icc.1 hp).2; omega⟩) j hj
      · have h1_ne : (1 : ℕ) ≠ k + 1 := by omega
        dsimp only [posSets_all]
        simp only [h1_ne, ↓reduceIte]
        exact hpos_prev_1
      · intro p hp
        dsimp only [posSets_all]
        by_cases hpk : p = k + 1
        · subst hpk
          have : ¬ (d (k + 1) + 1 ≤ d (k + 1)) := by omega
          simp only [↓reduceIte, this]
          exact ⟨hpm_card, fun u hu => by rw [hmerge_pos_eq]; exact hpm_mem u hu⟩
        · simp only [hpk, ↓reduceIte]
          exact hpos_prev_m p (mem_Icc.2 ⟨(mem_Icc.1 hp).1, by have := (mem_Icc.1 hp).2; omega⟩)
      · intro u hu
        have hIcc_p : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        have hIcc_d : Icc 1 (d (k + 1) + 1) = insert (d (k + 1) + 1) (Icc 1 (d (k + 1))) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        have hbiU_k1 : (Icc 1 (d (k + 1) + 1)).biUnion (posSets_all (k + 1)) =
            posSet_m ∪ (Icc 1 (d (k + 1))).biUnion posSets_now := by
          rw [hIcc_d, biUnion_insert]
          congr 1
          · dsimp only [posSets_all]
            have hnot : ¬ (d (k + 1) + 1 ≤ d (k + 1)) := by omega
            simp [hnot]
          · apply biUnion_congr rfl; intro j hj; dsimp only [posSets_all]; simp [(mem_Icc.1 hj).2]
        have hbiU_prev : (Icc 1 k).biUnion (fun p => (Icc 1 (d p + 1)).biUnion (posSets_all p)) =
            (Icc 1 k).biUnion (fun p => (Icc 1 (d p + 1)).biUnion (posSets_prev p)) := by
          apply biUnion_congr rfl; intro p hp
          have hne : p ≠ k + 1 := by have := (mem_Icc.1 hp).2; omega
          apply biUnion_congr rfl; intro j _; dsimp only [posSets_all]; simp [hne]
        rw [hIcc_p, biUnion_insert, hbiU_k1, hbiU_prev, mem_union, mem_union]
        have hprev_lt : ∀ x ∈ (Icc 1 k).biUnion (fun p => (Icc 1 (d p + 1)).biUnion (posSets_prev p)),
            x < pos₀ + winPrepCut sumWin mergeWin d k := by
          intro x hx
          obtain ⟨p, hp, hxp⟩ := mem_biUnion.1 hx
          obtain ⟨j, hj, hxpj⟩ := mem_biUnion.1 hxp
          have hprep_mono : ∀ a b, a ≤ b → winPrepCut sumWin mergeWin d a ≤ winPrepCut sumWin mergeWin d b := by
            intro a b hab; induction b with
            | zero =>
              have ha0 : a = 0 := by omega
              subst ha0; exact le_rfl
            | succ b' ihb =>
              by_cases hle' : a ≤ b'
              · exact (ihb hle').trans (by cases b' <;> simp only [winPrepCut] <;> omega)
              · have heq' : a = b' + 1 := by omega
                subst heq'; exact le_rfl
          by_cases hjd : j ≤ d p
          · obtain ⟨i, hi, rfl⟩ := (hpos_prev_s p hp j (mem_Icc.2 ⟨(mem_Icc.1 hj).1, hjd⟩)).2 x hxpj
            have hgi : (sumWin p (j - 1)).gate i < (sumWin p (j - 1)).cut := (sumWin p (j - 1)).hgate i hi
            have hsum_le : winSumCut sumWin p (j - 1) + ((sumWin p (j - 1)).cut + (sumWin p (j - 1)).warm) ≤
                winSumCut sumWin p (d p) := by
              have hsm : ∀ a b, a ≤ b → winSumCut sumWin p a ≤ winSumCut sumWin p b := by
                intro a b hab; induction hab with
                | refl => exact le_rfl
                | @step b' _ ihb => simp only [winSumCut]; omega
              simpa [winSumCut] using hsm (j - 1 + 1) (d p) (by have := (mem_Icc.1 hj).1; omega)
            unfold sumStartPos
            by_cases hp1 : p ≤ 1
            · have hpeq : p = 1 := by have := (mem_Icc.1 hp).1; omega
              subst hpeq; simp only [le_rfl, ↓reduceIte, add_zero]
              have h1k := hprep_mono 1 k hk1
              simp only [winPrepCut] at h1k; omega
            · simp only [hp1, ↓reduceIte]
              have hpk := hprep_mono p k (mem_Icc.1 hp).2
              obtain ⟨m', hm'⟩ : ∃ m', p = m' + 2 := ⟨p - 2, by omega⟩
              subst hm'
              have hsub1 : m' + 2 - 1 = m' + 1 := by omega
              rw [hsub1]; simp only [winPrepCut] at hpk ⊢; omega
          · have hjeq : j = d p + 1 := by have := (mem_Icc.1 hj).2; omega
            subst hjeq
            by_cases hp1 : p = 1
            · subst hp1; rw [hpos_prev_1] at hxpj; exact absurd hxpj (notMem_empty x)
            · have hp2 : p ∈ Icc 2 k := mem_Icc.2 ⟨by have := (mem_Icc.1 hp).1; omega, (mem_Icc.1 hp).2⟩
              obtain ⟨i, hi, rfl⟩ := (hpos_prev_m p hp2).2 x hxpj
              have hgi : (mergeWin p).gate i < (mergeWin p).cut := (mergeWin p).hgate i hi
              have hpk := hprep_mono p k (mem_Icc.1 hp).2
              obtain ⟨m', hm'⟩ : ∃ m', p = m' + 2 := ⟨p - 2, by have := (mem_Icc.1 hp2).1; omega⟩
              subst hm'; unfold mergeStartPos
              have hsub1 : m' + 2 - 1 = m' + 1 := by omega
              rw [hsub1]; simp only [winPrepCut] at hpk ⊢; omega
        have hnow_range : ∀ x ∈ (Icc 1 (d (k + 1))).biUnion posSets_now,
            pos₀ + winPrepCut sumWin mergeWin d k ≤ x ∧ x < pos₀ + len_pre := by
          intro x hx
          obtain ⟨j, hj, hxj⟩ := mem_biUnion.1 hx
          obtain ⟨i, hi, rfl⟩ := (hpos_now_spec j hj).2 x hxj
          have hgi : (sumWin (k + 1) (j - 1)).gate i < (sumWin (k + 1) (j - 1)).cut :=
            (sumWin (k + 1) (j - 1)).hgate i hi
          have hsum_le : winSumCut sumWin (k + 1) (j - 1) +
              ((sumWin (k + 1) (j - 1)).cut + (sumWin (k + 1) (j - 1)).warm) ≤
              winSumCut sumWin (k + 1) (d (k + 1)) := by
            have hsm : ∀ a b, a ≤ b → winSumCut sumWin (k + 1) a ≤ winSumCut sumWin (k + 1) b := by
              intro a b hab; induction hab with
              | refl => exact le_rfl
              | @step b' _ ihb => simp only [winSumCut]; omega
            simpa [winSumCut] using hsm (j - 1 + 1) (d (k + 1)) (by have := mem_Icc.1 hj; omega)
          unfold sumStartPos
          have : ¬ (k + 1 ≤ 1) := by omega
          simp only [this, ↓reduceIte, Nat.add_sub_cancel]
          dsimp only [len_pre]
          exact ⟨by omega, by omega⟩
        have hm_ge : ∀ x ∈ posSet_m, pos₀ + len_pre ≤ x := by
          intro x hx
          obtain ⟨i, _, rfl⟩ := hpm_mem x hx
          dsimp only [len_pre]; omega
        dsimp only [fullAct, act_pre_m, appendAct]
        by_cases hu_pre : u < len_pre
        · simp only [hu_pre, ↓reduceIte]
          by_cases hu_k : u < winPrepCut sumWin mergeWin d k
          · simp only [hu_k, ↓reduceIte]
            rw [hact_prev_iff u hu_k]
            constructor
            · exact Or.inr
            · rintro ((hm_in | hnow_in) | hprev_in)
              · have := hm_ge (pos₀ + u) hm_in; dsimp only [len_pre] at this; omega
              · have := (hnow_range (pos₀ + u) hnow_in).1; omega
              · exact hprev_in
          · simp only [hu_k, ↓reduceIte]
            have hu_sub : u - winPrepCut sumWin mergeWin d k < winSumCut sumWin (k + 1) (d (k + 1)) := by
              dsimp only [len_pre] at hu_pre; omega
            have hiff := hact_now_iff (u - winPrepCut sumWin mergeWin d k) hu_sub
            have hpos_add : (pos₀ + winPrepCut sumWin mergeWin d k) + (u - winPrepCut sumWin mergeWin d k) = pos₀ + u := by omega
            rw [hpos_add] at hiff
            rw [hiff]
            constructor
            · exact fun h => Or.inl (Or.inr h)
            · rintro ((hm_in | hnow_in) | hprev_in)
              · have := hm_ge (pos₀ + u) hm_in; omega
              · exact hnow_in
              · have := hprev_lt (pos₀ + u) hprev_in; omega
        · simp only [hu_pre, ↓reduceIte]
          have hu_m : u - len_pre < len_m := by omega
          have hiff := hact_m_iff (u - len_pre) hu_m
          have hpos_add : (pos₀ + len_pre) + (u - len_pre) = pos₀ + u := by omega
          rw [hpos_add] at hiff
          rw [hiff]
          constructor
          · exact fun h => Or.inl (Or.inl h)
          · rintro ((hm_in | hnow_in) | hprev_in)
            · exact hm_in
            · have := (hnow_range (pos₀ + u) hnow_in).2; omega
            · have := hprev_lt (pos₀ + u) hprev_in; dsimp only [len_pre] at hu_pre; omega
      · intro h hh96 tr htr
        simp only [PreparationTrace.taggedRows, List.mem_cons, List.mem_append, List.mem_map] at htr
        rcases htr with rfl | ⟨z, hz, rfl⟩ | htr_prev
        · dsimp only [R_all]
          have : ¬ (d (k + 1) + 1 ≤ d (k + 1)) := by omega
          simp only [↓reduceIte, this]
          exact hrow_merge h hh96
        · have hz_le : z.1 ≤ d (k + 1) := (st_now.tagged_exponent h z.1 z.2 hz).2.1
          dsimp only [R_all]; simp only [↓reduceIte, hz_le]
          exact hrows_now h hh96 z hz
        · have hp_le : tr.prep ≤ k := (trace_prev.tagged_exponent h tr htr_prev).2.1
          have hne : tr.prep ≠ k + 1 := by omega
          dsimp only [R_all]; simp only [hne, ↓reduceIte]
          exact hrows_prev h hh96 tr htr_prev

set_option maxHeartbeats 800000 in
/-- **Chapter 5 Unconditional End-to-End Main Theorem (`ROLLING-POOLS.md` Lemma (1))**:
From pure manuscript parameters `(P, G, L, d, g, n_real, K_real, Z, B)` and route-gate windows
`(sumWin, mergeWin)` — with ZERO external `PrepSchedule`, ZERO `ProbOk`, ZERO `hexp_budget`,
ZERO abstract `J_good/J_def`, and ZERO inner existential constants — constructs the actual full
route execution schedule `fullAct`, final retained level `r_final`, and full `PreparationTrace`,
such that on the actual executed final state
`s_final = replayPrefix valid s₀ fullAct (winPrepCut sumWin mergeWin d g) hcut_total`,
with the actual normalized ordinary unused loss
`R_actual = (∑ k ∈ (range totalCut).filter (fun k => fullAct k = none), routeOrdinaryLoss valid s₀ fullAct k) / K_real ^ 2`
and the actual executed sampling gate set
`sampGates = ((range totalCut).filter (fun k => (fullAct k).isSome)).image (fun k => pos₀ + k)`
(partitioned into `posSets p j` with `(posSets p j).card ≤ poolSize K_real (L p) j`),
all 5 bounds of Lemma (1) hold simultaneously with the **0-argument universal constants**
`canonCExp : ℝ` (`0 < canonCExp`, with uniform vanishing `rolling_eta_vanishes canonCExp`) and
`absCJ : ℝ` (`0 ≤ absCJ`). -/
theorem rolling_pools_lemma_one_unconditional {K : Type} [Field K] [CharZero K]
    {P : Route K} {n bound pos₀ D M₀ g : ℕ} (valid : P.Valid bound n) (s₀ : Reach P pos₀)
    (G : ℕ → Finset ℕ) (L : ℕ → ℝ) (d : ℕ → ℕ)
    (sumWin : ℕ → ℕ → GateWindow P n) (mergeWin : ℕ → GateWindow P n)
    (n_real K_real Z : ℝ) (B : ℝ≥0)
    (hg : 1 ≤ g)
    (hd_pos : ∀ p ∈ Icc 1 g, 1 ≤ d p)
    (hd : (↑(indices g) : Set ℕ).PairwiseDisjoint G)
    (hn : 256 ≤ n_real) (hK : 1 ≤ K_real) (hZ : 1 ≤ Z)
    (hP : n_real / 2 ≤ ((sourceUnionOne g G).card : ℝ))
    (hpos : ∀ p ∈ Icc 1 g, ∀ z ∈ G p, 0 < z ∧ z ≤ M₀)
    (hsub : ∀ p ∈ Icc 1 g, G p ⊆ s₀.val)
    (hM₀_card : D ≤ (s₀.val.filter fun a => M₀ ≤ a).card)
    (hbase : (2 : ℝ) ^ 20 ≤ L g)
    (hscale : ∀ i, 1 ≤ i → i < g → (3 / 2 : ℝ) * L (i + 1) ≤ L i)
    (hL1 : L 1 ≤ n_real)
    (hsize : ∀ i ∈ indices g, L i * (n_real / logTwo n_real) / 2 ≤ ((G i).card : ℝ) ∧
      ((G i).card : ℝ) ≤ 2 * L i * (n_real / logTwo n_real))
    (hh : ∀ i ∈ indices g, (2 : ℝ) ^ 71 * L i * logTwo (L i) ≤ ((2 ^ 16 * 2 ^ d i : ℕ) : ℝ))
    (hd_upper : ∀ i ∈ Icc 1 g, ((2 ^ 16 * 2 ^ d i : ℕ) : ℝ) ≤ (2 : ℝ) ^ 72 * L i * (Real.log (L i) / Real.log 2))
    (hG : ∀ i ∈ indices g, 0 < (G i).card)
    (hd_log : ∀ i ∈ Icc 1 g, (d i : ℝ) ≤ 3 * (Real.log (L i) / Real.log 2))
    (hB_pos : 0 < (B : ℝ)) (hB_le : (B : ℝ) ≤ 128 * K_real)
    (hKL2 : ∀ p ∈ Icc 1 g, L p ^ 2 ≤ K_real)
    (hKn : K_real ≤ n_real / logTwo n_real)
    (hL_pool : ∀ p ∈ Icc 1 g, ∀ j ∈ Icc 1 (d p + 1), (2 : ℝ) ^ 28 ≤ (L p) ^ (1 / (32 * Real.sqrt (j : ℝ))))
    (hcut_total : pos₀ + winPrepCut sumWin mergeWin d g ≤ n)
    (hcost_s : ∀ p ∈ Icc 1 g, ∀ j < d p, ∀ i,
      sumStartPos pos₀ sumWin mergeWin d p j + (sumWin p j).gate i < n →
        P.loss ⊤ (sumStartPos pos₀ sumWin mergeWin d p j + (sumWin p j).gate i) < D)
    (hfee_s : ∀ p ∈ Icc 1 g, ∀ j < d p, ∀ i,
      sumStartPos pos₀ sumWin mergeWin d p j + (sumWin p j).gate i < n →
        (P.loss ⊤ (sumStartPos pos₀ sumWin mergeWin d p j + (sumWin p j).gate i) : ℝ) ≤ B)
    (hwarm_s : ∀ p ∈ Icc 1 g, ∀ j < d p, ∃ G_w : Finset ℕ,
      (∀ i < (sumWin p j).warm, i ∈ G_w →
        P.loss ⊤ (sumStartPos pos₀ sumWin mergeWin d p j + (sumWin p j).cut + i) < D) ∧
      D ≤ ((range (sumWin p j).warm).filter fun i => i ∈ G_w).card)
    (h4qN_s : ∀ p ∈ Icc 1 g, ∀ j < d p, 4 * poolSize K_real (L p) (j + 1) ≤ (sumWin p j).N)
    (hN_theta_s : ∀ p ∈ Icc 1 g, ∀ j < d p,
      (1 / 1600 : ℝ) * thetaLevel K_real (L p) (canonWold K_real L d p (j + 1)) (j + 1) * L p * K_real /
        ((j + 1 : ℕ) : ℝ) ^ 2 ≤ ((sumWin p j).N : ℝ))
    (hN_err_s : ∀ p ∈ Icc 1 g, ∀ j < d p, (2 : ℝ) ^ 16 * L p ^ 4 ≤ ((sumWin p j).N : ℝ))
    (hN_ub_s : ∀ p ∈ Icc 1 g, ∀ j < d p,
      32 * L p ^ 4 * ((sumWin p j).N : ℝ) ≤ (poolSize K_real (L p) (j + 1) : ℝ) ^ 2)
    (hT5_s : ∀ p ∈ Icc 1 g, ∀ j < d p,
      Real.log (80 * (poolSize K_real (L p) (j + 1) : ℝ) / n_real ^ (-12 : ℝ) + 1) ≤
        (poolSize K_real (L p) (j + 1) : ℝ) * (n_real ^ (-9 / 20 : ℝ)) ^ 2 / 8)
    (hT6_s : ∀ p ∈ Icc 1 g, ∀ j < d p,
      Real.log (20 * (poolSize K_real (L p) (j + 1) : ℝ) *
        ((Icc 0 (4 * ((2 ^ prepScaleExp d g * M₀ : ℕ) : ℤ))).card : ℝ) + 1) ≤
        (1e-3 : ℝ) ^ 2 * (poolSize K_real (L p) (j + 1) : ℝ) ^ 3 /
          (2 * L p ^ 2 * K_real ^ 2 * (canonBMult (2 * poolSize K_real (L p) (j + 1)) : ℝ) ^ 2))
    (hT7_pre : ∀ p ∈ Icc 2 g,
      Real.log (20 * (poolSize K_real (L p) (d p) : ℝ) *
        ((Icc 0 (4 * ((2 ^ prepScaleExp d g * M₀ : ℕ) : ℤ))).card : ℝ) + 1) ≤
        (poolSize K_real (L p) (d p) : ℝ) * (1e-3 / (L p * K_real)) ^ 2 /
          (2 * (canonDold K_real L d p) ^ 2))
    (hcost_m : ∀ p ∈ Icc 2 g, ∀ i,
      mergeStartPos pos₀ sumWin mergeWin d p + (mergeWin p).gate i < n →
        P.loss ⊤ (mergeStartPos pos₀ sumWin mergeWin d p + (mergeWin p).gate i) < D)
    (hfee_m : ∀ p ∈ Icc 2 g, ∀ i,
      mergeStartPos pos₀ sumWin mergeWin d p + (mergeWin p).gate i < n →
        (P.loss ⊤ (mergeStartPos pos₀ sumWin mergeWin d p + (mergeWin p).gate i) : ℝ) ≤ B)
    (hwarm_m : ∀ p ∈ Icc 2 g, ∃ G_w : Finset ℕ,
      (∀ i < (mergeWin p).warm, i ∈ G_w →
        P.loss ⊤ (mergeStartPos pos₀ sumWin mergeWin d p + (mergeWin p).cut + i) < D) ∧
      D ≤ ((range (mergeWin p).warm).filter fun i => i ∈ G_w).card)
    (h4qN_m : ∀ p ∈ Icc 2 g, 4 * poolSize K_real (L p) (d p + 1) ≤ (mergeWin p).N)
    (hN_theta_m : ∀ p ∈ Icc 2 g,
      (1 / 1600 : ℝ) * thetaLevel K_real (L p) (canonWold K_real L d p (d p + 1)) (d p + 1) * L p * K_real /
        ((d p + 1 : ℕ) : ℝ) ^ 2 ≤ ((mergeWin p).N : ℝ))
    (hN_err_m : ∀ p ∈ Icc 2 g, (2 : ℝ) ^ 16 * L p ^ 4 ≤ ((mergeWin p).N : ℝ))
    (hN_ub_m : ∀ p ∈ Icc 2 g,
      32 * L p ^ 4 * ((mergeWin p).N : ℝ) ≤ (poolSize K_real (L p) (d p + 1) : ℝ) ^ 2)
    (hT5_m : ∀ p ∈ Icc 2 g,
      Real.log (80 * (poolSize K_real (L p) (d p + 1) : ℝ) / n_real ^ (-12 : ℝ) + 1) ≤
        (poolSize K_real (L p) (d p + 1) : ℝ) * (n_real ^ (-9 / 20 : ℝ)) ^ 2 / 8)
    (hT6_m : ∀ p ∈ Icc 2 g,
      Real.log (20 * (poolSize K_real (L p) (d p + 1) : ℝ) *
        ((Icc 0 (4 * ((2 ^ prepScaleExp d g * M₀ : ℕ) : ℤ))).card : ℝ) + 1) ≤
        (1e-3 : ℝ) ^ 2 * (poolSize K_real (L p) (d p + 1) : ℝ) ^ 3 /
          (2 * L p ^ 2 * K_real ^ 2 * (canonBMult (2 * poolSize K_real (L p) (d p + 1)) : ℝ) ^ 2))
    (hnondef_s : ∀ p ∈ Icc 1 g, Z < L p → ∀ j < d p, ∀ i < (sumWin p j).N,
      2 - thetaLevel K_real (L p) (canonWold K_real L d p (j + 1)) (j + 1) ≤
        (P.loss ⊤ (sumStartPos pos₀ sumWin mergeWin d p j + (sumWin p j).gate i) : ℝ) / K_real)
    (hnondef_m : ∀ p ∈ Icc 2 g, Z < L p → ∀ i < (mergeWin p).N,
      2 - thetaLevel K_real (L p) (canonWold K_real L d p (d p + 1)) (d p + 1) ≤
        (P.loss ⊤ (mergeStartPos pos₀ sumWin mergeWin d p + (mergeWin p).gate i) : ℝ) / K_real) :
    ∃ (fullAct : ℕ → Option (ℕ × ℕ)) (M_final : Law) (r_final : RetainedLevel M_final)
      (_ : PreparationTrace (originalMixtures G) d g r_final.out)
      (posSets : ℕ → ℕ → Finset ℕ),
      let totalCut := winPrepCut sumWin mergeWin d g
      let s_final := replayPrefix valid s₀ fullAct totalCut hcut_total
      let ν := r_final.out
      let R_actual :=
        (∑ k ∈ (range totalCut).filter (fun k => fullAct k = none),
          routeOrdinaryLoss valid s₀ fullAct k) / K_real ^ 2
      let sampGates := ((range totalCut).filter (fun k => (fullAct k).isSome)).image (fun k => pos₀ + k)
      let η := canonCExp * (1 / (Real.log (L g) / Real.log 2) ^ 3 +
        (Real.log (L g) / Real.log 2) / L g +
        L 1 * (Real.log (L 1) / Real.log 2) * n_real ^ (-1 / 10 : ℝ))
      -- Pivot support on actual final route state & prefix persistence
      s₀.val ⊆ s_final.val ∧
      (∃ x_out : ν.A → ℕ, (∀ a, ν.x a = (x_out a : ℤ)) ∧ (∀ a, x_out a ∈ s_final.val ∧ 0 < x_out a)) ∧
      -- Absolute positive constant canonCExp & uniform vanishing η = o(1)
      0 < canonCExp ∧ 0 ≤ R_actual ∧
      (∀ ε_t : ℝ, 0 < ε_t →
        ∃ L₀ : ℝ, 16 ≤ L₀ ∧ ∀ L_g' t' n' : ℝ, L₀ ≤ L_g' → 0 < t' → 0 < n' →
          t' * (Real.log t' / Real.log 2) * n' ^ (-1 / 10 : ℝ) ≤ 1 / (Real.log L_g' / Real.log 2) ^ 3 →
          canonCExp * (1 / (Real.log L_g' / Real.log 2) ^ 3 +
            (Real.log L_g' / Real.log 2) / L_g' +
            t' * (Real.log t' / Real.log 2) * n' ^ (-1 / 10 : ℝ)) ≤ ε_t) ∧
      -- Part 1: H-fold Fourier convolution bound (H = 2^16) with actual ordinary unused loss R_actual
      (∀ a : ℤ,
        OriginalOuter.atom (sampleWeight ν.w (2 ^ 16)) (samples ν.x (2 ^ 16)) a ≤
          (2 : ℝ) ^ (η * (R_actual + 1)) *
            ((2 : ℝ) ^ 62 * (logTwo n_real / (sourceUnionOne g G).card) *
              (2 : ℝ) ^ (-target (sourceUnionOne g G) (logTwo n_real)) + n_real ^ (-8 : ℝ))) ∧
      -- Part 2: Small-set mass bound
      (∀ A : Finset ℤ, (A.card : ℝ) ≤ 128 * K_real → setMass ν.w ν.x A ≤ (1 : ℝ) / 1000) ∧
      -- Part 3: Self-convolution bound
      (∀ z : ℤ,
        OriginalOuter.atom (ν.combine ν).w (ν.combine ν).x z ≤
          1 / (K_real * (L g) ^ (9 / 10 : ℝ))) ∧
      -- Part 4: Actual total sampling charge bound on the exact executed sampling gates sampGates
      (0 ≤ absCJ ∧
        sampGates = (Icc 1 g).biUnion (fun p => (Icc 1 (d p + 1)).biUnion (posSets p)) ∧
        (∀ p ∈ Icc 1 g, ∀ j ∈ Icc 1 (d p + 1), (posSets p j).card ≤ poolSize K_real (L p) j) ∧
        samplingCharge sampGates (fun u => (P.loss ⊤ u : ℝ)) K_real ≤
          absCJ * (1 + Z ^ (1 / 20 : ℝ))) ∧
      -- Part 5: Per-preparation sampling gate count bound
      (∀ i ∈ Icc 1 g,
        (∑ j ∈ Icc 1 (d i + 1), (poolSize K_real (L i) j : ℝ)) ≤ 644 * K_real * (L i) ^ (1 / 20 : ℝ)) := by
  have hL_ge : ∀ i ∈ Icc 1 g, (2 : ℝ) ^ 20 ≤ L i := by
    intro i hi
    obtain ⟨m, hm⟩ : ∃ m, g - i = m := ⟨g - i, rfl⟩
    have hgen : ∀ m i, i ∈ Icc 1 g → g - i = m → (2 : ℝ) ^ 20 ≤ L i := by
      intro m; induction m with
      | zero => intro i hi hm; have : i = g := by have := mem_Icc.1 hi; omega
                subst this; exact hbase
      | succ k ihk =>
        intro i hi hk
        have hlt : i < g := by have := mem_Icc.1 hi; omega
        have hnext := ihk (i + 1) (mem_Icc.2 ⟨by omega, by omega⟩) (by omega)
        linarith [hscale i (mem_Icc.1 hi).1 hlt]
    exact hgen m i hi hm
  have hL_pos : ∀ i ∈ Icc 1 g, 0 < L i := fun i hi =>
    (by positivity : (0 : ℝ) < (2 : ℝ) ^ 20).trans_le (hL_ge i hi)
  have hG_icc : ∀ i ∈ Icc 1 g, 0 < (G i).card := fun i hi => hG i (by simpa [indices] using hi)
  have hsize_lb_icc : ∀ i ∈ Icc 1 g, L i * (n_real / logTwo n_real) / 2 ≤ ((G i).card : ℝ) :=
    fun i hi => (hsize i (by simpa [indices] using hi)).1
  obtain ⟨fullAct, M_final, r_final, trace, posSets, R_fn,
    hsub_f, _, ⟨hcard_f, _, heps_f⟩, ⟨x_out, hxout_eq, hxout_props⟩,
    hocc_f, _, _, hpair_f, hRs_nn, hRm_nn, hR_dom,
    hpos_s, hpos_1, hpos_m, hact_iff_all, hrows_f⟩ :=
    prep_trace_unconditional valid s₀ G L d sumWin mergeWin K_real n_real B
      hg le_rfl hd_pos hK hL_ge hn hscale hB_pos hB_le hKL2 hKn hL_pool
      hG_icc hsize_lb_icc hsub hpos hM₀_card hd_log le_rfl hcut_total
      hcost_s hfee_s hwarm_s h4qN_s hN_theta_s hN_err_s hN_ub_s hT5_s hT6_s hT7_pre
      hcost_m hfee_m hwarm_m h4qN_m hN_theta_m hN_err_m hN_ub_m hT5_m hT6_m
  let totalCut := winPrepCut sumWin mergeWin d g
  let R_actual :=
    (∑ k ∈ (range totalCut).filter (fun k => fullAct k = none),
      routeOrdinaryLoss valid s₀ fullAct k) / K_real ^ 2
  have hR_actual_nn : 0 ≤ R_actual :=
    div_nonneg (sum_nonneg (fun k _ => routeOrdinaryLoss_nonneg valid s₀ fullAct k)) (sq_nonneg K_real)
  let trows := trace.taggedRows (2 ^ 15)
  let Wold_row : Fin trows.length → ℝ := fun idx =>
    canonWold K_real L d trows[idx.val].prep trows[idx.val].level
  let R_row : Fin trows.length → ℝ := fun idx =>
    R_fn trows[idx.val].prep trows[idx.val].level
  have hWold_pos_all : ∀ p ∈ Icc 1 g, ∀ j, 0 < canonWold K_real L d p j := by
    intro p hp j
    unfold canonWold
    by_cases hj1 : j ≤ 1
    · simp only [hj1, ↓reduceIte]; have := hL_pos p hp; positivity
    · simp only [hj1, ↓reduceIte]
      by_cases hjd : j ≤ d p
      · simp only [hjd, ↓reduceIte]
        unfold poolSize; have := hL_pos p hp
        exact_mod_cast Nat.ceil_pos.2 (by positivity : 0 < K_real * (L p) ^ (1 / (32 * Real.sqrt ((j - 1 : ℕ) : ℝ))))
      · simp only [hjd, ↓reduceIte]
        by_cases hp1 : p ≤ 1
        · simp only [hp1, ↓reduceIte]
          unfold poolSize; have := hL_pos 1 (mem_Icc.2 ⟨le_rfl, hg⟩)
          exact_mod_cast Nat.ceil_pos.2 (by positivity : 0 < K_real * (L 1) ^ (1 / (32 * Real.sqrt ((d 1 : ℕ) : ℝ))))
        · simp only [hp1, ↓reduceIte]
          apply lt_min
          · unfold poolSize; have := hL_pos p hp
            exact_mod_cast Nat.ceil_pos.2 (by positivity : 0 < K_real * (L p) ^ (1 / (32 * Real.sqrt ((d p : ℕ) : ℝ))))
          · unfold poolSize
            have hp_prev : p - 1 ∈ Icc 1 g := mem_Icc.2 ⟨by omega, by have := (mem_Icc.1 hp).2; omega⟩
            have := hL_pos (p - 1) hp_prev
            exact_mod_cast Nat.ceil_pos.2 (by positivity : 0 < K_real * (L (p - 1)) ^ (1 / (32 * Real.sqrt ((if p = 2 then d 1 else d (p - 1) + 1 : ℕ) : ℝ))))
  have hWold_row_pos : ∀ idx : Fin trows.length, 0 < Wold_row idx := by
    intro idx
    have hmem := List.getElem_mem idx.isLt
    have hprop := trace.tagged_exponent (2 ^ 15) trows[idx.val] hmem
    exact hWold_pos_all trows[idx.val].prep (mem_Icc.2 ⟨hprop.1, hprop.2.1⟩) trows[idx.val].level
  have hR_row_nn : ∀ idx : Fin trows.length, 0 ≤ R_row idx := by
    intro idx
    have hmem := List.getElem_mem idx.isLt
    have hprop := trace.tagged_exponent (2 ^ 15) trows[idx.val] hmem
    have hpmem : trows[idx.val].prep ∈ Icc 1 g := mem_Icc.2 ⟨hprop.1, hprop.2.1⟩
    dsimp only [R_row]
    by_cases hle : trows[idx.val].level ≤ d trows[idx.val].prep
    · exact hRs_nn _ hpmem _ (mem_Icc.2 ⟨hprop.2.2.1, hle⟩)
    · have heq : trows[idx.val].level = d trows[idx.val].prep + 1 := by
        have := hprop.2.2.2.1; omega
      have hp2 : 2 ≤ trows[idx.val].prep := by
        by_contra hlt
        have hp1 : trows[idx.val].prep = 1 := by omega
        have := trace.prep_one_level_le (2 ^ 15) trows[idx.val] hmem hp1
        rw [hp1] at hle; omega
      rw [heq]; exact hRm_nn _ (mem_Icc.2 ⟨hp2, hprop.2.1⟩)
  have hge_exp := global_exponent_from_tagged_charges trace L n_real K_real 102400 386
    Wold_row R_row hg hn hK (by norm_num) (by norm_num) hL_ge hscale hd_upper
    hWold_row_pos hR_row_nn
    (fun idx => (hrows_f (2 ^ 15) (by norm_num) trows[idx.val] (List.getElem_mem idx.isLt)).2.2)
  have hR_sum_le_actual : (∑ idx : Fin trows.length, R_row idx) / K_real ^ 2 ≤ R_actual := by
    apply div_le_div_of_nonneg_right _ (sq_nonneg K_real)
    have hfin : (∑ idx : Fin trows.length, R_row idx) =
        (trows.map (fun tr => R_fn tr.prep tr.level)).sum :=
      (list_sum_rows trows (fun tr => R_fn tr.prep tr.level)).symm
    rw [hfin, trace.taggedRows_map_sum (2 ^ 15) R_fn]
    exact hR_dom
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let u_g := Real.log (L g) / Real.log 2
  let u_1 := Real.log (L 1) / Real.log 2
  let E_rate := 1 / u_g ^ 3 + u_g / L g + L 1 * u_1 * n_real ^ (-1 / 10 : ℝ)
  let η := canonCExp * E_rate
  have hug_pos : 0 < u_g := div_pos (Real.log_pos (by linarith [hbase])) hlog2
  have hu1_pos : 0 < u_1 := div_pos (Real.log_pos (by linarith [hL_ge 1 (mem_Icc.2 ⟨le_rfl, hg⟩)])) hlog2
  have hE_nn : 0 ≤ E_rate := by
    have h1 := hL_pos 1 (mem_Icc.2 ⟨le_rfl, hg⟩)
    have h3 := hL_pos g (mem_Icc.2 ⟨hg, le_rfl⟩)
    have h5 : 0 < n_real := by linarith
    have _ := hu1_pos
    dsimp only [E_rate]; positivity
  have hη_nn : 0 ≤ η := mul_nonneg canonCExp_pos.le hE_nn
  have herr_tree : ∀ row ∈ trace.tree.rows (2 ^ 15), row.err ≤ 2 * n_real ^ (-12 : ℝ) := by
    intro row hrow
    rw [← trace.tagged_rows (2 ^ 15), List.mem_map] at hrow
    obtain ⟨tr, htr, rfl⟩ := hrow
    exact (hrows_f (2 ^ 15) (by norm_num) tr htr).2.1
  -- Combine eps sum + rel sum ≤ η * (R_actual + 1) * Real.log 2
  have hglobal_exp :
      (∑ i : Fin (trace.tree.rows (2 ^ 15)).length,
        (((trace.tree.rows (2 ^ 15))[i.val]).exponent : ℝ) *
          ((trace.tree.rows (2 ^ 15))[i.val]).eps) +
      (∑ i : Fin (trace.tree.rows (2 ^ 15)).length,
        (((trace.tree.rows (2 ^ 15))[i.val]).exponent : ℝ) *
          ((trace.tree.rows (2 ^ 15))[i.val]).rel) ≤
      η * (R_actual + 1) * Real.log 2 := by
    have heps_fin : (∑ i : Fin (trace.tree.rows (2 ^ 15)).length,
        (((trace.tree.rows (2 ^ 15))[i.val]).exponent : ℝ) *
          ((trace.tree.rows (2 ^ 15))[i.val]).eps) =
        ((trace.tree.rows (2 ^ 15)).map (fun r => (r.exponent : ℝ) * r.eps)).sum :=
      (list_sum_rows (trace.tree.rows (2 ^ 15)) (fun r => (r.exponent : ℝ) * r.eps)).symm
    have heps_le : ((trace.tree.rows (2 ^ 15)).map (fun r => (r.exponent : ℝ) * r.eps)).sum ≤
        (absCExp 102400 386 / (16 * Real.log 2)) * (E_rate * (R_actual + 1)) := by
      have hdiv : ((trace.tree.rows (2 ^ 15)).map (fun r => (r.exponent : ℝ) * r.eps)).sum ≤
          (absCExp 102400 386 / (16 * Real.log 2)) *
            ((1 / u_g ^ 3) * ((∑ idx, R_row idx) / K_real ^ 2) + u_g / L g + L 1 * u_1 * n_real ^ (-1 / 10 : ℝ)) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        linarith
      refine hdiv.trans ?_
      apply mul_le_mul_of_nonneg_left _ (by have := absCExp_pos 102400 386 (by norm_num); positivity)
      have h1 : (1 / u_g ^ 3) * ((∑ idx, R_row idx) / K_real ^ 2) ≤ (1 / u_g ^ 3) * R_actual :=
        mul_le_mul_of_nonneg_left hR_sum_le_actual (by positivity)
      have h2 : 0 ≤ u_g / L g + L 1 * u_1 * n_real ^ (-1 / 10 : ℝ) := by
        have := hL_pos g (mem_Icc.2 ⟨hg, le_rfl⟩)
        have := hL_pos 1 (mem_Icc.2 ⟨le_rfl, hg⟩)
        have : 0 < n_real := by linarith
        positivity
      have h3 : 0 ≤ 1 / u_g ^ 3 := by positivity
      dsimp only [E_rate]
      nlinarith
    have hrel_le : (∑ i : Fin (trace.tree.rows (2 ^ 15)).length,
        (((trace.tree.rows (2 ^ 15))[i.val]).exponent : ℝ) *
          ((trace.tree.rows (2 ^ 15))[i.val]).rel) ≤
        (6 * (2 : ℝ) ^ 74) * (E_rate * (R_actual + 1)) := by
      have hrel_eq : (∑ i : Fin (trace.tree.rows (2 ^ 15)).length,
          (((trace.tree.rows (2 ^ 15))[i.val]).exponent : ℝ) *
            ((trace.tree.rows (2 ^ 15))[i.val]).rel) =
          ∑ idx : Fin trows.length, (trows[idx.val].data.exponent : ℝ) * trows[idx.val].data.rel := by
        rw [← list_sum_rows (trace.tree.rows (2 ^ 15)) (fun r => (r.exponent : ℝ) * r.rel),
          ← trace.tagged_rows (2 ^ 15), List.map_map]
        exact list_sum_rows trows (fun tr => (tr.data.exponent : ℝ) * tr.data.rel)
      rw [hrel_eq]
      have h1 : (∑ idx : Fin trows.length, (trows[idx.val].data.exponent : ℝ) * trows[idx.val].data.rel) ≤
          ∑ idx : Fin trows.length,
            (trows[idx.val].data.exponent : ℝ) * (1 / (L trows[idx.val].prep) ^ 2 + n_real ^ (-1 / 10 : ℝ)) := by
        apply sum_le_sum; intro idx _
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        rw [(hrows_f (2 ^ 15) (by norm_num) trows[idx.val] (List.getElem_mem idx.isLt)).1]
        have hrp : n_real ^ (-1 / 5 : ℝ) ≤ n_real ^ (-1 / 10 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        have hpos_L : 0 ≤ 1 / (L trows[idx.val].prep) ^ 2 := by positivity
        linarith
      have h2 := tagged_rows_err_sum trace L n_real hg (by linarith) hL_ge hscale hd_upper
      have hsqrt23 : Real.sqrt (2 / 3 : ℝ) ≤ 5 / 6 := by
        rw [Real.sqrt_le_iff]; norm_num
      have hden_inv : 1 / (1 - Real.sqrt (2 / 3 : ℝ)) ≤ 6 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      have hug_Lg_nn : 0 ≤ u_g / L g := div_nonneg hug_pos.le (hL_pos g (mem_Icc.2 ⟨hg, le_rfl⟩)).le
      have hL1_nn : 0 ≤ L 1 * u_1 * n_real ^ (-1 / 10 : ℝ) := by
        have := hL_pos 1 (mem_Icc.2 ⟨le_rfl, hg⟩)
        have : 0 < n_real := by linarith
        positivity
      have h3 : (u_g / L g) / (1 - Real.sqrt (2 / 3 : ℝ)) ≤ 6 * (u_g / L g) := by
        rw [div_eq_mul_one_div, mul_comm]
        exact mul_le_mul_of_nonneg_right hden_inv hug_Lg_nn
      have h4 : (2 : ℝ) ^ 74 * ((u_g / L g) / (1 - Real.sqrt (2 / 3 : ℝ)) + 3 * L 1 * u_1 * n_real ^ (-1 / 10 : ℝ)) ≤
          (6 * (2 : ℝ) ^ 74) * E_rate := by
        have : 0 ≤ 1 / u_g ^ 3 := by positivity
        dsimp only [E_rate]; nlinarith
      have h5 : (6 * (2 : ℝ) ^ 74) * E_rate ≤ (6 * (2 : ℝ) ^ 74) * (E_rate * (R_actual + 1)) := by
        nlinarith
      exact h1.trans (h2.trans (h4.trans h5))
    rw [heps_fin]
    have hsum := add_le_add heps_le hrel_le
    have hrew : (absCExp 102400 386 / (16 * Real.log 2)) * (E_rate * (R_actual + 1)) +
        (6 * (2 : ℝ) ^ 74) * (E_rate * (R_actual + 1)) = η * (R_actual + 1) * Real.log 2 := by
      dsimp only [η, canonCExp]
      field_simp [hlog2.ne']
    exact hsum.trans hrew.le
  -- Row count bound ≤ n_real ^ 4 / 2
  have hcount_tr : ((trace.tree.rows (2 ^ 15)).length : ℝ) ≤ n_real ^ 4 / 2 := by
    rw [trace.rows_length (2 ^ 15)]
    exact row_count_le_n4 L d g n_real hg hn
      (fun i hi => (by norm_num : (2 : ℝ) ≤ 2 ^ 20).trans (hL_ge i hi)) hL1 hscale hd_log
  -- Part 4: Actual executed sampling gate set sampGates = biUnion posSets, and samplingCharge bound ≤ absCJ * (1 + Z^(1/20))
  let sampGates := ((range totalCut).filter (fun k => (fullAct k).isSome)).image (fun k => pos₀ + k)
  have hsamp_eq : sampGates = (Icc 1 g).biUnion (fun p => (Icc 1 (d p + 1)).biUnion (posSets p)) := by
    ext x
    simp only [sampGates, mem_image, mem_filter, mem_range]
    constructor
    · rintro ⟨k, ⟨hk, hsome⟩, rfl⟩
      exact (hact_iff_all k hk).1 hsome
    · intro hbi
      -- Show pos₀ ≤ x ∧ x < pos₀ + totalCut
      have hrange_x : pos₀ ≤ x ∧ x < pos₀ + totalCut := by
        obtain ⟨p, hp, hxp⟩ := mem_biUnion.1 hbi
        obtain ⟨j, hj, hxpj⟩ := mem_biUnion.1 hxp
        have hprep_mono : ∀ a b, a ≤ b → winPrepCut sumWin mergeWin d a ≤ winPrepCut sumWin mergeWin d b := by
          intro a b hab; induction b with
          | zero =>
            have ha0 : a = 0 := by omega
            subst ha0; exact le_rfl
          | succ b' ihb =>
            by_cases hle' : a ≤ b'
            · exact (ihb hle').trans (by cases b' <;> simp only [winPrepCut] <;> omega)
            · have heq' : a = b' + 1 := by omega
              subst heq'; exact le_rfl
        by_cases hjd : j ≤ d p
        · obtain ⟨i, hi, rfl⟩ := (hpos_s p hp j (mem_Icc.2 ⟨(mem_Icc.1 hj).1, hjd⟩)).2 x hxpj
          have hgi : (sumWin p (j - 1)).gate i < (sumWin p (j - 1)).cut := (sumWin p (j - 1)).hgate i hi
          have hsum_le : winSumCut sumWin p (j - 1) + ((sumWin p (j - 1)).cut + (sumWin p (j - 1)).warm) ≤
              winSumCut sumWin p (d p) := by
            have hsm : ∀ a b, a ≤ b → winSumCut sumWin p a ≤ winSumCut sumWin p b := by
              intro a b hab; induction hab with
              | refl => exact le_rfl
              | @step b' _ ihb => simp only [winSumCut]; omega
            simpa [winSumCut] using hsm (j - 1 + 1) (d p) (by have := (mem_Icc.1 hj).1; omega)
          unfold sumStartPos
          by_cases hp1 : p ≤ 1
          · have hpeq : p = 1 := by have := (mem_Icc.1 hp).1; omega
            subst hpeq; simp only [le_rfl, ↓reduceIte, add_zero]
            have h1g := hprep_mono 1 g hg
            dsimp only [totalCut]; simp only [winPrepCut] at h1g; omega
          · simp only [hp1, ↓reduceIte]
            have hpg := hprep_mono p g (mem_Icc.1 hp).2
            obtain ⟨m', hm'⟩ : ∃ m', p = m' + 2 := ⟨p - 2, by omega⟩
            subst hm'; dsimp only [totalCut]
            have hsub1 : m' + 2 - 1 = m' + 1 := by omega
            rw [hsub1]; simp only [winPrepCut] at hpg ⊢; omega
        · have hjeq : j = d p + 1 := by have := (mem_Icc.1 hj).2; omega
          subst hjeq
          by_cases hp1 : p = 1
          · subst hp1; rw [hpos_1] at hxpj; exact absurd hxpj (notMem_empty x)
          · have hp2 : p ∈ Icc 2 g := mem_Icc.2 ⟨by have := (mem_Icc.1 hp).1; omega, (mem_Icc.1 hp).2⟩
            obtain ⟨i, hi, rfl⟩ := (hpos_m p hp2).2 x hxpj
            have hgi : (mergeWin p).gate i < (mergeWin p).cut := (mergeWin p).hgate i hi
            have hpg := hprep_mono p g (mem_Icc.1 hp).2
            obtain ⟨m', hm'⟩ : ∃ m', p = m' + 2 := ⟨p - 2, by have := (mem_Icc.1 hp2).1; omega⟩
            subst hm'; dsimp only [totalCut]; unfold mergeStartPos
            have hsub1 : m' + 2 - 1 = m' + 1 := by omega
            rw [hsub1]; simp only [winPrepCut] at hpg ⊢; omega
      refine ⟨x - pos₀, ⟨by omega, ?_⟩, by omega⟩
      have hpos_sub : pos₀ + (x - pos₀) = x := by omega
      rw [hact_iff_all (x - pos₀) (by omega), hpos_sub]
      exact hbi
  have hScard_all : ∀ p ∈ Icc 1 g, ∀ j ∈ Icc 1 (d p + 1),
      (posSets p j).card ≤ poolSize K_real (L p) j := by
    intro p hp j hj
    by_cases hle : j ≤ d p
    · exact (hpos_s p hp j (mem_Icc.2 ⟨(mem_Icc.1 hj).1, hle⟩)).1.le
    · have hjeq : j = d p + 1 := by have := (mem_Icc.1 hj).2; omega
      subst hjeq
      by_cases hp1 : p = 1
      · subst hp1; rw [hpos_1]; simp
      · exact (hpos_m p (mem_Icc.2 ⟨by have := (mem_Icc.1 hp).1; omega, (mem_Icc.1 hp).2⟩)).1.le
  have hWold_ge2 : ∀ p ∈ Icc 1 g, ∀ j ∈ Icc 2 (d p + 1),
      (poolSize K_real (L p) (j - 1) : ℝ) / 2 ≤ canonWold K_real L d p j := by
    intro p hp j hj
    unfold canonWold
    have hj_not1 : ¬ (j ≤ 1) := by have := (mem_Icc.1 hj).1; omega
    simp only [hj_not1, ↓reduceIte]
    by_cases hjd : j ≤ d p
    · simp only [hjd, ↓reduceIte]
      have : (0 : ℝ) ≤ (poolSize K_real (L p) (j - 1) : ℝ) := Nat.cast_nonneg _
      linarith
    · simp only [hjd, ↓reduceIte]
      have hjeq : j - 1 = d p := by have := (mem_Icc.1 hj).2; omega
      rw [hjeq]
      by_cases hp1 : p ≤ 1
      · have hpeq : p = 1 := by have := (mem_Icc.1 hp).1; omega
        subst hpeq; simp only [le_rfl, ↓reduceIte]
        have : (0 : ℝ) ≤ (poolSize K_real (L 1) (d 1) : ℝ) := Nat.cast_nonneg _
        linarith
      · simp only [hp1, ↓reduceIte]
        apply le_min
        · have : (0 : ℝ) ≤ (poolSize K_real (L p) (d p) : ℝ) := Nat.cast_nonneg _
          linarith
        · have hp_prev : p - 1 ∈ Icc 1 g := mem_Icc.2 ⟨by omega, by have := (mem_Icc.1 hp).2; omega⟩
          have hL_le : L p ≤ L (p - 1) := by
            have hst := hscale (p - 1) (by omega) (by have := (mem_Icc.1 hp).2; omega)
            have heq : p - 1 + 1 = p := by omega
            rw [heq] at hst; linarith [hL_pos p hp]
          set j_prev := if p = 2 then d 1 else d (p - 1) + 1
          have hjprev_pos : 1 ≤ j_prev := by
            dsimp only [j_prev]; split_ifs with hp2eq
            · exact hd_pos 1 (mem_Icc.2 ⟨le_rfl, hg⟩)
            · omega
          have hjprev_le : j_prev ≤ d (p - 1) + 1 := by
            dsimp only [j_prev]; split_ifs with hp2eq
            · subst hp2eq; simp only [Nat.reduceSub]; omega
            · exact le_rfl
          have hbase_prev : 2 ≤ (L (p - 1)) ^ (1 / (32 * Real.sqrt (j_prev : ℝ))) := by
            have h28 := hL_pool (p - 1) hp_prev j_prev (mem_Icc.2 ⟨hjprev_pos, hjprev_le⟩)
            linarith [show (2 : ℝ) ≤ (2 : ℝ) ^ 28 by norm_num]
          exact poolSize_merge_cushion K_real (L p) (L (p - 1)) (d p) (d (p - 1)) j_prev
            hK (hL_ge p hp) hL_le
            (by simpa [logTwo] using hh p (by simpa [indices] using hp))
            (hd_upper (p - 1) hp_prev) hjprev_pos hjprev_le hbase_prev
  have hCJ_sum := actual_total_sampling_charge_bound_abs K_real Z g L d
    (canonWold K_real L d) posSets (fun _ _ u => (P.loss ⊤ u : ℝ))
    hK hZ (fun p hp => (by norm_num : (2 : ℝ) ≤ 2 ^ 20).trans (hL_ge p hp))
    hscale hd_log
    (fun p _ => by unfold canonWold; simp)
    hWold_ge2 hScard_all
    (fun _ _ _ _ _ _ => Nat.cast_nonneg _)
    (fun p hp hlt j hj u hu => by
      by_cases hle : j ≤ d p
      · obtain ⟨i, hi, rfl⟩ := (hpos_s p hp j (mem_Icc.2 ⟨(mem_Icc.1 hj).1, hle⟩)).2 u hu
        have hj1 : j - 1 + 1 = j := by have := (mem_Icc.1 hj).1; omega
        have hnd := hnondef_s p hp hlt (j - 1) (by have := (mem_Icc.1 hj).1; omega) i hi
        rwa [hj1] at hnd
      · have hjeq : j = d p + 1 := by have := (mem_Icc.1 hj).2; omega
        subst hjeq
        by_cases hp1 : p = 1
        · subst hp1; rw [hpos_1] at hu; exact absurd hu (notMem_empty u)
        · have hp2 : p ∈ Icc 2 g := mem_Icc.2 ⟨by have := (mem_Icc.1 hp).1; omega, (mem_Icc.1 hp).2⟩
          obtain ⟨i, hi, rfl⟩ := (hpos_m p hp2).2 u hu
          exact hnondef_m p hp2 hlt i hi)
  have hsamp_charge_le : samplingCharge sampGates (fun u => (P.loss ⊤ u : ℝ)) K_real ≤
      absCJ * (1 + Z ^ (1 / 20 : ℝ)) := by
    refine (?_ : samplingCharge sampGates (fun u => (P.loss ⊤ u : ℝ)) K_real ≤
      ∑ p ∈ Icc 1 g, ∑ j ∈ Icc 1 (d p + 1),
        samplingCharge (posSets p j) (fun u => (P.loss ⊤ u : ℝ)) K_real).trans hCJ_sum
    rw [hsamp_eq]
    unfold samplingCharge
    have hKp : 0 < K_real := by linarith
    have hbi1 : ∀ {α : Type} [DecidableEq α] (I : Finset α) (F : α → Finset ℕ),
        (∑ u ∈ I.biUnion F, max (2 - (P.loss ⊤ u : ℝ) / K_real) 0 / K_real) ≤
          ∑ a ∈ I, ∑ u ∈ F a, max (2 - (P.loss ⊤ u : ℝ) / K_real) 0 / K_real := by
      intro α _ I F
      induction I using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have hui := Finset.sum_union_inter (s₁ := F a) (s₂ := s.biUnion F)
          (f := fun u => max (2 - (P.loss ⊤ u : ℝ) / K_real) 0 / K_real)
        have hinter_nn : 0 ≤ ∑ u ∈ F a ∩ s.biUnion F, max (2 - (P.loss ⊤ u : ℝ) / K_real) 0 / K_real :=
          Finset.sum_nonneg (fun u _ => div_nonneg (le_max_right _ 0) hKp.le)
        linarith
    refine (hbi1 (Icc 1 g) (fun p => (Icc 1 (d p + 1)).biUnion (posSets p))).trans ?_
    exact sum_le_sum (fun p _ => hbi1 (Icc 1 (d p + 1)) (posSets p))
  -- Wire into rolling_pools_lemma_one for Parts 1, 2, 3, 5!
  let j_final := if g = 1 then d 1 else d g + 1
  have hgm : g ∈ Icc 1 g := mem_Icc.2 ⟨hg, le_rfl⟩
  have hjf_mem : j_final ∈ Icc 1 (d g + 1) := by
    dsimp only [j_final]; split_ifs with hg1
    · subst hg1; exact mem_Icc.2 ⟨hd_pos 1 (mem_Icc.2 ⟨le_rfl, le_rfl⟩), by omega⟩
    · exact mem_Icc.2 ⟨by omega, le_rfl⟩
  have hW_final : (2 : ℝ) ^ 22 * K_real ≤ (r_final.S.card : ℝ) := by
    rw [hcard_f]
    have h1 := poolSize_ge K_real (L g) j_final
    have h2 := hL_pool g hgm j_final hjf_mem
    nlinarith [show (2 : ℝ) ^ 22 ≤ (2 : ℝ) ^ 28 by norm_num]
  have hjf_pos : 1 ≤ j_final := (mem_Icc.1 hjf_mem).1
  have hjf_log : (j_final : ℝ) ≤ 3 * u_g := by
    dsimp only [j_final]
    split_ifs with hg1
    · subst hg1; exact hd_log 1 (mem_Icc.2 ⟨le_rfl, le_rfl⟩)
    · have hLg_pos := hL_pos g hgm
      have hu_ge896 : 896 ≤ u_g := by
        have h1 := hL_pool g hgm 1 (mem_Icc.2 ⟨le_rfl, by omega⟩)
        simp only [Nat.cast_one, Real.sqrt_one, mul_one] at h1
        have hln := Real.log_le_log (by positivity) h1
        rw [Real.log_pow, Real.log_rpow hLg_pos] at hln; push_cast at hln
        have hdiv := div_le_div_of_nonneg_right hln hlog2.le
        rw [mul_div_cancel_right₀ _ hlog2.ne'] at hdiv
        have hrew : 1 / 32 * Real.log (L g) / Real.log 2 = u_g / 32 := by dsimp only [u_g]; ring
        linarith
      have hdg_ub : (d g : ℝ) ≤ u_g + Real.log u_g / Real.log 2 + 56 := by
        have hup := hd_upper g hgm
        have h56 : (2 : ℝ) ^ d g ≤ (2 : ℝ) ^ (56 : ℕ) * L g * u_g := by
          have hcast : ((2 ^ 16 * 2 ^ d g : ℕ) : ℝ) = (2 : ℝ) ^ (16 : ℕ) * (2 : ℝ) ^ d g := by push_cast; ring
          rw [hcast] at hup
          nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (16 : ℕ) by positivity]
        have hln := Real.log_le_log (by positivity) h56
        rw [Real.log_pow, Real.log_mul (by positivity) hug_pos.ne',
          Real.log_mul (by positivity) hLg_pos.ne', Real.log_pow] at hln
        push_cast at hln
        have hdiv := div_le_div_of_nonneg_right hln hlog2.le
        rw [mul_div_cancel_right₀ _ hlog2.ne', add_div, add_div, mul_div_cancel_right₀ _ hlog2.ne'] at hdiv
        change (d g : ℝ) ≤ 56 + u_g + Real.log u_g / Real.log 2 at hdiv
        linarith
      have hlog_u_le : Real.log u_g / Real.log 2 ≤ u_g := by
        rw [div_le_iff₀ hlog2]
        have hln2 : Real.log (u_g / 2) ≤ u_g / 2 - 1 := Real.log_le_sub_one_of_pos (by linarith)
        rw [Real.log_div hug_pos.ne' (by norm_num)] at hln2
        have hlog2_lt : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
        have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
        nlinarith
      push_cast
      change (d g : ℝ) + 1 ≤ 3 * u_g
      linarith
  have hmain := rolling_pools_lemma_one r_final trace L n_real K_real Z
    hd (by linarith) hK hZ hP
    (fun z hz => by
      unfold sourceUnionOne at hz
      rw [Finset.mem_biUnion] at hz
      obtain ⟨p, hp, hzp⟩ := hz
      exact (hpos p (by simpa [indices] using hp) z hzp).1)
    hbase hscale hsize hh hG hd_log
    R_actual η hR_actual_nn hη_nn hcount_tr herr_tree hglobal_exp
    (canonB0 K_real (L g)) (max (canonB0 K_real (L g)) (max D ⌈128 * K_real⌉₊)) j_final
    hW_final (canonB0_le K_real (L g) (by linarith) (hL_pos g hgm)) (le_max_left _ _)
    (fun A hA =>
      ((Nat.cast_le (α := ℝ)).1 (hA.trans (Nat.le_ceil (128 * K_real)))).trans
        ((le_max_right D _).trans (le_max_right _ _)))
    hocc_f hjf_pos hjf_log heps_f hpair_f
    (fun _ => 0) (fun _ => 0)
    (fun i hi => by
      have := hL_pos i hi
      have : 0 ≤ Real.log (L i) / Real.log 2 :=
        div_nonneg (Real.log_nonneg (by linarith [hL_ge i hi])) hlog2.le
      positivity)
    (fun _ _ _ => le_rfl)
    (fun i hi _ => by have := hL_pos i hi; positivity)
  exact ⟨fullAct, M_final, r_final, trace, posSets,
    hsub_f,
    ⟨x_out, hxout_eq, fun a => ⟨(hxout_props a).1, (hxout_props a).2.1⟩⟩,
    canonCExp_pos, hR_actual_nn,
    fun ε_t hε_t => rolling_eta_vanishes canonCExp ε_t canonCExp_pos hε_t,
    hmain.1, hmain.2.1, hmain.2.2.1,
    ⟨absCJ_nonneg, hsamp_eq, hScard_all, hsamp_charge_le⟩,
    hmain.2.2.2.2⟩

end
end MultiplicationBudget.RollingFourier

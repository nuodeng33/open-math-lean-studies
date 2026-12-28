module

public import RollingFourier.FullBlock
public import RollingFourier.DeficientWindow

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset Real OriginalOuter ActivationBudget CutRanks Variations Specialization LocalFlags
open scoped NNReal
noncomputable section

/-- Congruence of `PreparationTrace` when the source law family agrees on `Icc 1 g`. -/
def PreparationTrace.congrSources {P₁ P₂ : ℕ → Law} {d : ℕ → ℕ} {g : ℕ} {q : Law}
    (h : ∀ i ∈ Icc 1 g, P₁ i = P₂ i) :
    PreparationTrace P₁ d g q → PreparationTrace P₂ d g q
  | .first cur => .first (h 1 (by simp) ▸ cur)
  | .next (i := i) prev now merge =>
    .next (prev.congrSources (fun j hj => h j (mem_Icc.2 ⟨(mem_Icc.1 hj).1, by have ⟨hj1, hj2⟩ := mem_Icc.1 hj; omega⟩)))
      (h (i + 1) (mem_Icc.2 ⟨by omega, le_rfl⟩) ▸ now) merge

lemma PreparationTrace.congrSources_taggedRows {P₁ P₂ : ℕ → Law} {d : ℕ → ℕ} {g : ℕ} {q : Law}
    (h : ∀ i ∈ Icc 1 g, P₁ i = P₂ i) (pt : PreparationTrace P₁ d g q) (m : ℕ) :
    (pt.congrSources h).taggedRows m = pt.taggedRows m := by
  induction pt with
  | first cur =>
    dsimp only [PreparationTrace.congrSources, PreparationTrace.taggedRows]
    have h1 : P₁ 1 = P₂ 1 := h 1 (by simp)
    have hst : ∀ {A B q' : Law} (heq : A = B) (s : SumTrace A (d 1) q'),
        (heq ▸ s : SumTrace B (d 1) q').taggedRows m = s.taggedRows m := by
      intro A B q' heq s; subst heq; rfl
    rw [hst h1 cur]
  | @next i _ _ prev now merge ih =>
    dsimp only [PreparationTrace.congrSources, PreparationTrace.taggedRows]
    have hi : P₁ (i + 1) = P₂ (i + 1) := h (i + 1) (mem_Icc.2 ⟨by omega, le_rfl⟩)
    have hst : ∀ {A B q' : Law} (heq : A = B) (s : SumTrace A (d (i + 1)) q'),
        (heq ▸ s : SumTrace B (d (i + 1)) q').taggedRows m = s.taggedRows m := by
      intro A B q' heq s; subst heq; rfl
    rw [hst hi now, ih]

/-- `replayPrefix` depends only on actions strictly before `k`. -/
lemma replayPrefix_eq_of_eq_lt {K : Type} [Field K] [CharZero K]
    {P : Route K} {n bound pos : ℕ} (valid : P.Valid bound n)
    (s : Reach P pos) (act₁ act₂ : ℕ → Option (ℕ × ℕ)) (k : ℕ)
    (hk : pos + k ≤ n) (heq : ∀ j < k, act₁ j = act₂ j) :
    replayPrefix valid s act₁ k hk = replayPrefix valid s act₂ k hk := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [replayPrefix]
    rw [ih (by omega) (fun j hj => heq j (by omega)), heq m (by omega)]

/-- Helper: `replayPrefix` starting from `0` is invariant under appending future actions after `len₁`. -/
lemma replayPrefix_zero_append_left {K : Type} [Field K] [CharZero K]
    {P : Route K} {n bound len₁ u : ℕ} (valid : P.Valid bound n)
    (s₀ : Reach P 0) (act₁ act₂ : ℕ → Option (ℕ × ℕ))
    (hu : u ≤ len₁) (h1 : u ≤ n) :
    replayPrefix valid s₀ (appendAct len₁ act₁ act₂) u (by omega) =
      replayPrefix valid s₀ act₁ u (by omega) := by
  apply replayPrefix_eq_of_eq_lt
  intro j hj
  simp [appendAct, show j < len₁ by omega]

/-- Canonical ordinary pivot at step `u` of replay `(s₀, act)`. -/
def replayPivot {K : Type} [Field K] [CharZero K]
    {P : Route K} {n bound : ℕ} (valid : P.Valid bound n)
    (s₀ : Reach P 0) (act : ℕ → Option (ℕ × ℕ)) (u : ℕ) : ℕ :=
  if hu : 0 + u < n then
    (choose_gate_plan valid hu (replayPrefix valid s₀ act u (by omega)).property).z
  else 0

lemma replayPivot_append_left {K : Type} [Field K] [CharZero K]
    {P : Route K} {n bound len₁ u : ℕ} (valid : P.Valid bound n)
    (s₀ : Reach P 0) (act₁ act₂ : ℕ → Option (ℕ × ℕ)) (hu : u ≤ len₁) :
    replayPivot valid s₀ (appendAct len₁ act₁ act₂) u = replayPivot valid s₀ act₁ u := by
  unfold replayPivot
  split_ifs with hlt
  · exact congrArg (fun (s : Reach P (0 + u)) => (choose_gate_plan valid hlt s.property).z)
      (replayPrefix_zero_append_left valid s₀ act₁ act₂ hu (by omega))
  · rfl

/-- Helper: at an ordinary step `u < pos ≤ n`, `replayPivot` is in the state at `pos`. -/
lemma replayPivot_mem_after {K : Type} [Field K] [CharZero K]
    {P : Route K} {n bound u pos : ℕ} (valid : P.Valid bound n)
    (s₀ : Reach P 0) (act : ℕ → Option (ℕ × ℕ))
    (hu : u < pos) (hpos : pos ≤ n) (hnone : act u = none) :
    replayPivot valid s₀ act u ∈ (replayPrefix valid s₀ act pos (by omega)).val := by
  have hlt : 0 + u < n := by omega
  simp only [replayPivot, hlt, ↓reduceDIte]
  have h1 : (choose_gate_plan valid hlt (replayPrefix valid s₀ act u (by omega)).property).z ∈
      (replayPrefix valid s₀ act (u + 1) (by omega)).val := by
    simp only [replayPrefix, hnone, replayStep_none]
    exact mem_insert_self _ _
  exact replayPrefix_persists valid s₀ act (u + 1) pos (by omega) (by omega) h1

/-- Helper: on any ordinary gate `u ≥ D` with `P.loss ⊤ u < D`, we have `0 < g.b ∧ g.a < g.z ∧ 0 < g.z`. -/
lemma ord_gate_pos_of_avail {K : Type} [Field K] [CharZero K]
    {P : Route K} {n bound u D : ℕ} (valid : P.Valid bound n)
    (s : Reach P u) (hu : u < n) (hDu : D ≤ u) (hloss : P.loss ⊤ u < D) :
    let g := choose_gate_plan valid hu s.property
    0 < g.b ∧ g.a < g.z ∧ 0 < g.z := by
  intro g
  have hch : charge s.val g.a g.b g.z ≤ P.loss ⊤ u := g.select.le
  by_contra hnot
  have hshort : g.b = 0 ∨ g.z ≤ g.a := by omega
  have hex := g.select.exception s.property valid hu hshort
  omega

/-- Helper: `replayPivot` is injective across distinct ordinary steps `< n`. -/
lemma replayPivot_inj {K : Type} [Field K] [CharZero K]
    {P : Route K} {n bound u₁ u₂ : ℕ} (valid : P.Valid bound n)
    (s₀ : Reach P 0) (act : ℕ → Option (ℕ × ℕ))
    (hu₁ : u₁ < n) (hu₂ : u₂ < n) (hn₁ : act u₁ = none) (hn₂ : act u₂ = none)
    (heq : replayPivot valid s₀ act u₁ = replayPivot valid s₀ act u₂) :
    u₁ = u₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmem := replayPivot_mem_after valid s₀ act hlt hu₂.le hn₁
    rw [heq] at hmem
    have hlt₂ : 0 + u₂ < n := by omega
    simp only [replayPivot, hlt₂, ↓reduceDIte] at hmem
    exact (choose_gate_plan valid hlt₂ (replayPrefix valid s₀ act u₂ (by omega)).property).select.fresh hmem
  · have hmem := replayPivot_mem_after valid s₀ act hgt hu₁.le hn₂
    rw [← heq] at hmem
    have hlt₁ : 0 + u₁ < n := by omega
    simp only [replayPivot, hlt₁, ↓reduceDIte] at hmem
    exact (choose_gate_plan valid hlt₁ (replayPrefix valid s₀ act u₁ (by omega)).property).select.fresh hmem

/-- Helper: `sched.b_end p ≤ sched.b_start q` for `1 ≤ p < q ≤ sched.g + 1`. -/
lemma sched_b_end_le_b_start {K : Type} [Field K] [CharZero K]
    {P : Route K} {n p_cut : ℕ} {s_real : ℝ}
    (sched : BlockSchedule P n p_cut s_real) {p q : ℕ}
    (hp1 : 1 ≤ p) (hpq : p < q) (hq : q ≤ sched.g + 1) :
    sched.b_end p ≤ sched.b_start q := by
  induction q with
  | zero => omega
  | succ m ih =>
    by_cases heq : p = m
    · subst heq; exact sched.hb_mono p (mem_Icc.2 ⟨hp1, by omega⟩)
    · have h1 := ih (by omega) (by omega)
      have h2 := (sched.hb_range m (mem_Icc.2 ⟨by omega, by omega⟩)).2.1
      have h3 := sched.hb_mono m (mem_Icc.2 ⟨by omega, by omega⟩)
      omega

/-- Helper: available gates across blocks `1 .. g + 1` are pairwise disjoint and partition `availGates D p_cut`. -/
lemma block_available_partition {K : Type} [Field K] [CharZero K]
    {P : Route K} {n p_cut : ℕ} {s_real : ℝ}
    (sched : BlockSchedule P n p_cut s_real) :
    let K_real := (n : ℝ) / logTwo (n : ℝ)
    (↑(Icc 1 (sched.g + 1)) : Set ℕ).PairwiseDisjoint
      (fun p => availGates P K_real (sched.b_start p) (sched.b_end p)) ∧
    (Icc 1 (sched.g + 1)).biUnion
      (fun p => availGates P K_real (sched.b_start p) (sched.b_end p)) =
      availGates P K_real sched.D p_cut := by
  intro K_real
  have hdisj : (↑(Icc 1 (sched.g + 1)) : Set ℕ).PairwiseDisjoint
      (fun p => availGates P K_real (sched.b_start p) (sched.b_end p)) := by
    intro p hp q hq hne
    rw [mem_coe, mem_Icc] at hp hq
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hxp hxq
    unfold availGates at hxp hxq
    rw [mem_filter, mem_Ico] at hxp hxq
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := sched_b_end_le_b_start sched hp.1 hlt hq.2; omega
    · have := sched_b_end_le_b_start sched hq.1 hgt hp.2; omega
  refine ⟨hdisj, ?_⟩
  have hsub : (Icc 1 (sched.g + 1)).biUnion
      (fun p => availGates P K_real (sched.b_start p) (sched.b_end p)) ⊆
      availGates P K_real sched.D p_cut := by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := mem_biUnion.1 hx
    have hrg := sched.hb_range p hp
    unfold availGates at hxp ⊢
    rw [mem_filter, mem_Ico] at hxp ⊢
    exact ⟨⟨by omega, by omega⟩, hxp.2⟩
  apply Finset.eq_of_subset_of_card_le hsub
  rw [Finset.card_biUnion (fun p hp q hq hne => hdisj hp hq hne)]
  rw [show Icc 1 (sched.g + 1) = insert (sched.g + 1) (Icc 1 sched.g) by
        ext x; simp only [mem_Icc, mem_insert]; omega,
      Finset.sum_insert (by simp)]
  have hsum_g : ∑ p ∈ Icc 1 sched.g, (availGates P K_real (sched.b_start p) (sched.b_end p)).card =
      ∑ p ∈ Icc 1 sched.g, sched.N_block p :=
    Finset.sum_congr rfl fun p hp => sched.hb_card p hp
  rw [hsum_g, sched.hb_rem_card, add_comm, sched.hN_sum]

/-- Helper: `sched.L p ≤ 65 * sched.L (p + 1)` for `1 ≤ p < sched.g`. -/
lemma sched_L_ratio_le_65 {K : Type} [Field K] [CharZero K]
    {P : Route K} {n p_cut p : ℕ} {s_real : ℝ}
    (hn : N₀_sched ≤ (n : ℝ)) (hs_pos : 0 < s_real)
    (sched : BlockSchedule P n p_cut s_real) (hp1 : 1 ≤ p) (hpg : p < sched.g) :
    sched.L p ≤ 65 * sched.L (p + 1) := by
  set K_real := (n : ℝ) / logTwo (n : ℝ)
  have hK_ge1 := K_real_ge_one_of_N0 hn
  have hK_pos : 0 < K_real := by linarith only [hK_ge1]
  have hp : p ∈ Icc 1 sched.g := mem_Icc.2 ⟨hp1, by omega⟩
  have hp_next : p + 1 ∈ Icc 1 sched.g := mem_Icc.2 ⟨by omega, by omega⟩
  have hLp_100 := sched_L_ge_pow100 sched hs_pos p hp
  have ⟨hdp_pos, _, _, _⟩ := canonD_specs (sched.L p) hLp_100
  rw [← sched.hd_eq p hp] at hdp_pos
  have hw0 := sched.hw_range p hp 0 (by unfold prepLevels; split_ifs <;> omega)
  have hsub : availGates P K_real (sched.w_start p 0) (sched.w_end p 0) ⊆
      availGates P K_real (sched.b_start (p + 1)) (sched.b_end (p + 1)) := by
    intro x hx
    unfold availGates at hx ⊢
    rw [mem_filter, mem_Ico] at hx ⊢
    exact ⟨⟨by omega, by omega⟩, hx.2⟩
  have hcard_le := Finset.card_le_card hsub
  rw [sched.hw_card p hp 0 (by unfold prepLevels; split_ifs <;> omega),
      sched.hb_card (p + 1) hp_next] at hcard_le
  have hfl : sched.L p * K_real / 64 - 1 ≤ (targetWinSize K_real sched.L p 1 : ℝ) := by
    unfold targetWinSize; simp only [Nat.cast_one, one_pow, mul_one]
    linarith [Nat.lt_floor_add_one (sched.L p * K_real / 64)]
  have hcard_r : (targetWinSize K_real sched.L p 1 : ℝ) ≤ (sched.N_block (p + 1) : ℝ) := by
    exact_mod_cast hcard_le
  have hN_eq : (sched.N_block (p + 1) : ℝ) = sched.L (p + 1) * K_real := by
    rw [sched.hL_eq (p + 1) hp_next, div_mul_cancel₀ _ hK_pos.ne']
  have hLnext_100 := sched_L_ge_pow100 sched hs_pos (p + 1) hp_next
  have h64 : (64 : ℝ) ≤ sched.L (p + 1) * K_real := by
    have : (64 : ℝ) ≤ (2 : ℝ) ^ (100 : ℕ) := by norm_num
    nlinarith only [this, hLnext_100, hK_ge1]
  have hmul : sched.L p * K_real ≤ 65 * sched.L (p + 1) * K_real := by
    linarith only [hfl, hcard_r, hN_eq, h64]
  nlinarith only [hmul, hK_pos]

/-- Helper: total sampling gates in preparation `p` is at most `(L p)^(1/2) * K_real`. -/
lemma block_sampling_card_le {K : Type} [Field K] [CharZero K]
    {P : Route K} {n p_cut p : ℕ} {s_real : ℝ}
    (hn : N₀_sched ≤ (n : ℝ)) (hs_pos : 0 < s_real)
    (sched : BlockSchedule P n p_cut s_real) (hp : p ∈ Icc 1 sched.g) :
    let K_real := (n : ℝ) / logTwo (n : ℝ)
    (∑ j ∈ Icc 1 (prepLevels sched.d p), (poolSize K_real (sched.L p) j : ℝ)) ≤
      (sched.L p) ^ (1 / 2 : ℝ) * K_real := by
  intro K_real
  have hK_ge1 := K_real_ge_one_of_N0 hn
  have hK_pos : 0 < K_real := by linarith only [hK_ge1]
  have hLp_pos := sched_L_pos sched hs_pos p hp
  have hLp_100 := sched_L_ge_pow100 sched hs_pos p hp
  have ⟨_, _, _, hdp_log⟩ := canonD_specs (sched.L p) hLp_100
  rw [← sched.hd_eq p hp] at hdp_log
  have h1 : ∀ j ∈ Icc 1 (prepLevels sched.d p),
      (poolSize K_real (sched.L p) j : ℝ) ≤ 2 * K_real * (sched.L p) ^ (1 / 32 : ℝ) := fun j hj =>
    poolSize_le_base K_real (sched.L p) j hK_ge1 (le_trans (by norm_num) hLp_100) (mem_Icc.1 hj).1
  have hsum : (∑ j ∈ Icc 1 (prepLevels sched.d p), (poolSize K_real (sched.L p) j : ℝ)) ≤
      (prepLevels sched.d p : ℝ) * (2 * K_real * (sched.L p) ^ (1 / 32 : ℝ)) := by
    calc (∑ j ∈ Icc 1 (prepLevels sched.d p), (poolSize K_real (sched.L p) j : ℝ))
      _ ≤ ∑ _j ∈ Icc 1 (prepLevels sched.d p), (2 * K_real * (sched.L p) ^ (1 / 32 : ℝ)) :=
          Finset.sum_le_sum h1
      _ = _ := by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hprep_ub : (prepLevels sched.d p : ℝ) ≤ 4 * logTwo (sched.L p) := by
    have hlog := sched.hL_log p hp
    unfold prepLevels
    split_ifs
    · have : (sched.d p : ℝ) ≤ 3 * logTwo (sched.L p) := hdp_log
      linarith only [this, hlog]
    · push_cast
      have : (sched.d p : ℝ) ≤ 3 * logTwo (sched.L p) := hdp_log
      linarith only [this, hlog]
  have ⟨hl1, _⟩ := log2_bounds
  have hlog_rpow : logTwo (sched.L p) ≤ 16 * (sched.L p) ^ (1 / 8 : ℝ) := by
    have ha := logTwo_le_rpow (sched.L p) (1 / 8) hLp_pos (by norm_num)
    have hb : (1 / 16 : ℝ) ≤ (1 / 8 : ℝ) * Real.log 2 := by linarith only [hl1]
    refine ha.trans ?_; rw [div_le_iff₀ (by positivity)]
    nlinarith only [hb, Real.rpow_pos_of_pos hLp_pos (1 / 8 : ℝ)]
  have hpow_ge : (128 : ℝ) ≤ (sched.L p) ^ (11 / 32 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hLp_100 (by norm_num : (0 : ℝ) ≤ 11 / 32)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at h
    refine le_trans ?_ h
    have : (128 : ℝ) = (2 : ℝ) ^ ((7 : ℕ) : ℝ) := by norm_num
    rw [this]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hmul : (sched.L p) ^ (1 / 8 : ℝ) * (sched.L p) ^ (1 / 32 : ℝ) * (sched.L p) ^ (11 / 32 : ℝ) =
      (sched.L p) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hLp_pos, ← Real.rpow_add hLp_pos]; norm_num
  have hstep1 : (prepLevels sched.d p : ℝ) * (2 * K_real * (sched.L p) ^ (1 / 32 : ℝ)) ≤
      (4 * (16 * (sched.L p) ^ (1 / 8 : ℝ))) * (2 * K_real * (sched.L p) ^ (1 / 32 : ℝ)) := by
    gcongr; linarith only [hprep_ub, hlog_rpow]
  have hstep2 : (4 * (16 * (sched.L p) ^ (1 / 8 : ℝ))) * (2 * K_real * (sched.L p) ^ (1 / 32 : ℝ)) =
      (128 * ((sched.L p) ^ (1 / 8 : ℝ) * (sched.L p) ^ (1 / 32 : ℝ))) * K_real := by ring
  have hstep3 : 128 * ((sched.L p) ^ (1 / 8 : ℝ) * (sched.L p) ^ (1 / 32 : ℝ)) ≤ (sched.L p) ^ (1 / 2 : ℝ) := by
    rw [← hmul]
    have hpos := mul_pos (Real.rpow_pos_of_pos hLp_pos (1 / 8 : ℝ)) (Real.rpow_pos_of_pos hLp_pos (1 / 32 : ℝ))
    nlinarith only [hpow_ge, hpos]
  exact hsum.trans (hstep1.trans (by rw [hstep2]; exact mul_le_mul_of_nonneg_right hstep3 hK_pos.le))

/-- Helper: for `1 ≤ p < sched.g`, sampling gates in Block `p + 1` is at most `L (p + 1) * K_real / 4`. -/
lemma block_sampling_le_quarter {K : Type} [Field K] [CharZero K]
    {P : Route K} {n p_cut p : ℕ} {s_real : ℝ}
    (hn : N₀_sched ≤ (n : ℝ)) (hs_pos : 0 < s_real)
    (sched : BlockSchedule P n p_cut s_real) (hp1 : 1 ≤ p) (hpg : p < sched.g) :
    let K_real := (n : ℝ) / logTwo (n : ℝ)
    (∑ j ∈ Icc 1 (prepLevels sched.d p), (poolSize K_real (sched.L p) j : ℝ)) ≤
      sched.L (p + 1) * K_real / 4 := by
  intro K_real
  have hK_pos : 0 < K_real := lt_of_lt_of_le (by norm_num) (K_real_ge_one_of_N0 hn)
  have hp : p ∈ Icc 1 sched.g := mem_Icc.2 ⟨hp1, by omega⟩
  have hp_next : p + 1 ∈ Icc 1 sched.g := mem_Icc.2 ⟨by omega, by omega⟩
  have h1 := block_sampling_card_le hn hs_pos sched hp
  have hrat := sched_L_ratio_le_65 hn hs_pos sched hp1 hpg
  have hLnext_pos := sched_L_pos sched hs_pos (p + 1) hp_next
  have hLnext_100 := sched_L_ge_pow100 sched hs_pos (p + 1) hp_next
  have h2 : (sched.L p) ^ (1 / 2 : ℝ) ≤ (65 * sched.L (p + 1)) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (sched_L_pos sched hs_pos p hp).le hrat (by norm_num)
  have h65 : (65 : ℝ) ^ (1 / 2 : ℝ) ≤ 9 := by
    have h := Real.rpow_le_rpow (by norm_num) (show (65 : ℝ) ≤ 9 ^ (2 : ℕ) by norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 9)] at h
    simpa using h
  have h36 : (36 : ℝ) ≤ (sched.L (p + 1)) ^ (1 / 2 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hLnext_100 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show ((100 : ℕ) : ℝ) * (1 / 2) = ((50 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    linarith [h, show (36 : ℝ) ≤ (2 : ℝ) ^ (50 : ℕ) by norm_num]
  have hsq : (sched.L (p + 1)) ^ (1 / 2 : ℝ) * (sched.L (p + 1)) ^ (1 / 2 : ℝ) = sched.L (p + 1) := by
    rw [← Real.rpow_add hLnext_pos]; norm_num
  have h3 : (sched.L p) ^ (1 / 2 : ℝ) ≤ sched.L (p + 1) / 4 := by
    rw [Real.mul_rpow (by norm_num) hLnext_pos.le] at h2
    nlinarith only [h2, h65, h36, hsq, Real.rpow_pos_of_pos hLnext_pos (1 / 2 : ℝ)]
  refine h1.trans ?_
  have : sched.L (p + 1) * K_real / 4 = (sched.L (p + 1) / 4) * K_real := by ring
  rw [this]; exact mul_le_mul_of_nonneg_right h3 hK_pos.le

/-- Helper: `D ≤ L p * K_real / 4` for any `p ∈ Icc 1 sched.g`. -/
lemma sched_D_le_quarter_block {K : Type} [Field K] [CharZero K]
    {P : Route K} {n p_cut p : ℕ} {s_real : ℝ}
    (hn : N₀_sched ≤ (n : ℝ)) (hs_pos : 0 < s_real)
    (sched : BlockSchedule P n p_cut s_real) (hp : p ∈ Icc 1 sched.g) :
    let K_real := (n : ℝ) / logTwo (n : ℝ)
    (sched.D : ℝ) ≤ sched.L p * K_real / 4 := by
  intro K_real
  have hK_ge1 := K_real_ge_one_of_N0 hn
  have hLp_100 := sched_L_ge_pow100 sched hs_pos p hp
  have hD_le : (sched.D : ℝ) ≤ 130 * K_real := by
    rw [sched.hD_eq]; push_cast
    have hcl := Nat.ceil_lt_add_one (by linarith only [hK_ge1] : (0 : ℝ) ≤ 128 * K_real)
    linarith only [hcl, hK_ge1]
  have h520 : (520 : ℝ) ≤ sched.L p := le_trans (by norm_num) hLp_100
  nlinarith only [hD_le, h520, hK_ge1]

/-- Helper: `s_D` after `D` ordinary steps from `s₀ : Reach P 0` has `≥ D` positive pivots. -/
lemma initial_D_positive_pivots {K : Type} [Field K] [CharZero K]
    {P : Route K} {n bound D : ℕ} (valid : P.Valid bound n)
    (s₀ : Reach P 0) (hD_le : D ≤ n) :
    D ≤ ((replayOrd valid s₀ D (by omega)).val.filter fun a => 0 < a).card := by
  set S := (replayOrd valid s₀ D (by omega)).val
  have hcard : S.card = D + 2 := by simpa only [Nat.zero_add] using (replayOrd valid s₀ D (by omega)).property.reached.card valid (by omega : 0 + D ≤ n)
  have hsplit : (S.filter fun a => 0 < a).card + (S.filter fun a => ¬ 0 < a).card = S.card :=
    Finset.card_filter_add_card_filter_not _
  have hzero : (S.filter fun a => ¬ 0 < a).card ≤ 1 := by
    apply Finset.card_le_one.2
    intro a ha b hb
    rw [mem_filter] at ha hb; omega
  omega

/-- Helper: if `M_new` is the `D`-th largest element of `S` and `S` has `≥ D` elements `≥ B`, then `B ≤ M_new`. -/
lemma dth_largest_ge_of_card {S : Finset ℕ} {D M_new B : ℕ}
    (hfew : (S.filter fun a => M_new < a).card < D)
    (hmany : D ≤ (S.filter fun a => B ≤ a).card) : B ≤ M_new := by
  by_contra hlt
  have hsub : S.filter (fun a => B ≤ a) ⊆ S.filter (fun a => M_new < a) := by
    intro a ha
    rw [mem_filter] at ha ⊢
    exact ⟨ha.1, by omega⟩
  have := Finset.card_le_card hsub
  omega

/-- Inductive interleaved rolling replay across Blocks `1 .. k + 1` (`1 ≤ k ≤ sched.g`),
with held-out top-`D` carry-over across blocks so only the final `< D` pivots are ever omitted. -/
theorem interleaved_replay_prefix_v4 {K : Type} [Field K] [CharZero K]
    {P : Route K} {n bound p_cut k : ℕ} {s_real : ℝ}
    (valid : P.Valid bound n) (hp_cut : p_cut ≤ n)
    (hn : N₀_sched ≤ (n : ℝ)) (hs_pos : 0 < s_real)
    (sched : BlockSchedule P n p_cut s_real)
    (s₀ : Reach P 0)
    (hk1 : 1 ≤ k) (hkg : k ≤ sched.g) :
    let K_real := (n : ℝ) / logTwo (n : ℝ)
    let end_pos := sched.b_end (k + 1)
    let m_blk := if k < sched.g then k + 1 else k
    let j_k := if k = 1 then sched.d 1 else sched.d k + 1
    ∃ (act : ℕ → Option (ℕ × ℕ)) (G idx : ℕ → Finset ℕ) (H_hold : Finset ℕ) (M_cur : ℕ)
      (M_law : Law) (r_k : RetainedLevel M_law)
      (pt : PreparationTrace (originalMixtures G) sched.d k r_k.out)
      (posSets : ℕ → ℕ → Finset ℕ) (R_all : ℕ → ℕ → ℝ),
      let s_end := replayPrefix valid s₀ act end_pos (by
        have hrg := sched.hb_range (k + 1) (mem_Icc.2 ⟨by omega, by omega⟩); omega)
      let ordAll := ((Icc 1 m_blk).biUnion (fun p => availGates P K_real (sched.b_start p) (sched.b_end p))).filter
        (fun u => act u = none)
      -- 1. All sampling actions in [0, end_pos) are exactly the posSets of Preps 1..k
      (∀ p ∈ Icc 1 k, ∀ j ∈ Icc 1 (prepLevels sched.d p),
        (posSets p j).card = poolSize K_real (sched.L p) j ∧
        ∀ u ∈ posSets p j, u ∈ availGates P K_real (sched.w_start p (j - 1)) (sched.w_end p (j - 1))) ∧
      (∀ u < end_pos, (act u).isSome = true ↔
        u ∈ (Icc 1 k).biUnion (fun p => (Icc 1 (prepLevels sched.d p)).biUnion (posSets p))) ∧
      -- 2. Source index sets idx 1..m_blk and held-out set H_hold
      ((↑(Icc 1 m_blk) : Set ℕ).PairwiseDisjoint idx) ∧
      (∀ p ∈ Icc 1 m_blk, Disjoint (idx p) H_hold) ∧
      ((Icc 1 m_blk).biUnion idx ∪ H_hold = ordAll) ∧
      H_hold.card < sched.D ∧
      (∀ p ∈ Icc 1 m_blk,
        G p = (idx p).image (replayPivot valid s₀ act) ∧
        (G p).card = (idx p).card ∧
        sched.L p * K_real / 2 ≤ ((G p).card : ℝ) ∧
        ((G p).card : ℝ) ≤ 2 * sched.L p * K_real ∧
        0 < (G p).card ∧
        G p ⊆ s_end.val ∧
        (∀ z ∈ G p, 0 < z ∧ z ≤ M_cur)) ∧
      ((↑(Icc 1 m_blk) : Set ℕ).PairwiseDisjoint G) ∧
      (∀ p ∈ Icc 1 m_blk, (G p).card + (G 1).card ≤ n) ∧
      sched.D ≤ (s_end.val.filter fun a => M_cur ≤ a).card ∧
      -- 3. Retained level r_k invariants
      (r_k.S.card = poolSize K_real (sched.L k) j_k ∧
        Fintype.card r_k.out.A = poolSize K_real (sched.L k) j_k ∧
        r_k.T ≤ 2 * poolSize K_real (sched.L k) j_k ∧ r_k.eps ≤ 1e-4) ∧
      (∃ x_out : r_k.out.A → ℕ,
        (∀ a, r_k.out.x a = (x_out a : ℤ)) ∧
        (∀ a, x_out a ∈ s_end.val ∧ 0 < x_out a ∧ x_out a ≤ M_cur)) ∧
      (∀ b, canonB0 K_real (sched.L k) ≤ b →
        b ≤ max (canonB0 K_real (sched.L k)) (max sched.D ⌈128 * K_real⌉₊) →
        ¬ ∃ J : Finset (Fin r_k.T), J.card = 16 * b ∧ (J.image r_k.sample).card ≤ b) ∧
      (∀ U : Finset ℤ, U.card < sched.D →
        setMass r_k.out.w r_k.out.x U ≤
          16 * ((U.card : ℝ) + (canonB0 K_real (sched.L k) : ℝ)) / (poolSize K_real (sched.L k) j_k : ℝ)) ∧
      (∀ z : ℤ, OriginalOuter.atom r_k.out.w r_k.out.x z ≤
        (canonBMult (2 * poolSize K_real (sched.L k) j_k) : ℝ) / (poolSize K_real (sched.L k) j_k : ℝ)) ∧
      (∀ z : ℤ, OriginalOuter.atom (r_k.out.combine r_k.out).w (r_k.out.combine r_k.out).x z ≤
        2 * (1.01 : ℝ) ^ j_k / (sched.L k * K_real)) ∧
      -- 4. Ordinary loss accounting, good-or-deficient dichotomy, and tagged rows
      (∀ p ∈ Icc 1 k, ∀ j ∈ Icc 1 (prepLevels sched.d p), 0 ≤ R_all p j) ∧
      ((∑ p ∈ Icc 1 k, ∑ j ∈ Icc 1 (prepLevels sched.d p), R_all p j) ≤
        ∑ u ∈ (range end_pos).filter (fun u => act u = none),
          routeOrdinaryLoss valid s₀ act u) ∧
      (∀ p ∈ Icc 1 k,
        (∀ j ∈ Icc 1 (prepLevels sched.d p), ∀ u ∈ posSets p j,
          2 * K_real - (P.loss ⊤ u : ℝ) ≤
            thetaLevel K_real (sched.L p) (canonWold K_real sched.L sched.d p j) j * K_real) ∨
        (∃ j0 < prepLevels sched.d p,
          isDeficient P (availGates P K_real (sched.w_start p j0) (sched.w_end p j0)) K_real
            (thetaLevel K_real (sched.L p) (canonWold K_real sched.L sched.d p (j0 + 1)) (j0 + 1)))) ∧
      (∀ h : ℕ, 96 ≤ 2 * h → ∀ tr ∈ pt.taggedRows h,
        tr.prep ∈ Icc 1 k ∧ 1 ≤ tr.level ∧ tr.level ≤ prepLevels sched.d tr.prep ∧
        tr.data.rel = (n : ℝ) ^ (-1 / 5 : ℝ) ∧
        tr.data.err ≤ 2 * (n : ℝ) ^ (-12 : ℝ) ∧
        tr.data.eps ≤
          102400 * ((tr.level : ℝ) ^ 2 * K_real /
            (thetaLevel K_real (sched.L tr.prep) (canonWold K_real sched.L sched.d tr.prep tr.level) tr.level *
              sched.L tr.prep * canonWold K_real sched.L sched.d tr.prep tr.level)) *
            (R_all tr.prep tr.level / K_real ^ 2) +
          386 * (1 / sched.L tr.prep ^ 2 + (n : ℝ) ^ (-1 / 10 : ℝ))) := by
  classical
  intro K_real
  have hK_ge1 := K_real_ge_one_of_N0 hn
  have hK_pos : 0 < K_real := by linarith only [hK_ge1]
  have hD_pos : 0 < sched.D := by rw [sched.hD_eq]; omega
  have hpart := block_available_partition sched
  -- Helper: any u in availGates P K_real a b with D ≤ a and b ≤ p_cut has P.loss ⊤ u < D
  have havail_loss_lt_D : ∀ u a b, sched.D ≤ a → b ≤ p_cut →
      u ∈ availGates P K_real a b → P.loss ⊤ u < sched.D := by
    clear hk1 hkg; intro u a b ha hb hu
    unfold availGates at hu; rw [mem_filter, mem_Ico] at hu
    rw [sched.hD_eq]
    have hcl : (P.loss ⊤ u : ℝ) ≤ (⌈128 * K_real⌉₊ : ℝ) := hu.2.trans (Nat.le_ceil _)
    have hle : P.loss ⊤ u ≤ ⌈128 * K_real⌉₊ := by exact_mod_cast hcl
    dsimp only [K_real] at hle; omega
  -- Helper: for any ordinary replay up to pos (D ≤ pos ≤ p_cut), card of positive pivots ≥ D
  have hpos_pivots_ge_D : ∀ (pos : ℕ) (hD_le : sched.D ≤ pos) (hpos_le : pos ≤ n)
      (act_p : ℕ → Option (ℕ × ℕ)) (hnone : ∀ u < sched.D, act_p u = none),
      sched.D ≤ ((replayPrefix valid s₀ act_p pos (by omega)).val.filter fun a => 0 < a).card := by
    clear hk1 hkg; intro pos hD_le hpos_le act_p hnone
    have hD_eq : (replayPrefix valid s₀ act_p sched.D (by omega)).val =
        (replayOrd valid s₀ sched.D (by omega)).val := by
      congr 1; exact replayPrefix_eq_of_eq_lt valid s₀ act_p (fun _ => none) sched.D (by omega) hnone
    have hsub : (replayPrefix valid s₀ act_p sched.D (by omega)).val ⊆
        (replayPrefix valid s₀ act_p pos (by omega)).val :=
      replayPrefix_persists valid s₀ act_p sched.D pos hD_le (by omega)
    have h1 := initial_D_positive_pivots valid s₀ (by omega : sched.D ≤ n)
    rw [← hD_eq] at h1
    exact h1.trans (card_le_card (filter_subset_filter _ hsub))
  -- Induction on k
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · -- Base case: k = 1 (Blocks 1 and 2)
      subst hm0
      have hp1 : (1 : ℕ) ∈ Icc 1 sched.g := mem_Icc.2 ⟨le_rfl, sched.hg_ge⟩
      have hb1_rg := sched.hb_range 1 (mem_Icc.2 ⟨le_rfl, by have := sched.hg_ge; omega⟩)
      have hb2_rg := sched.hb_range 2 (mem_Icc.2 ⟨by omega, by have := sched.hg_ge; omega⟩)
      have hb12 : sched.b_end 1 ≤ sched.b_start 2 := sched.hb_mono 1 hp1
      -- Replay [0, b_start 2) ordinarily
      let act_pre : ℕ → Option (ℕ × ℕ) := fun _ => none
      let s_b1 := replayOrd valid s₀ (sched.b_end 1) (by omega)
      let s_b2_start : Reach P (sched.b_start 2) :=
        ⟨(replayOrd valid s₀ (sched.b_start 2) (by omega)).val, by
          simpa using (replayOrd valid s₀ (sched.b_start 2) (by omega)).property⟩
      have hpos_b1 : sched.D ≤ (s_b1.val.filter fun a => 0 < a).card :=
        hpos_pivots_ge_D (sched.b_end 1) (by omega) (by omega) act_pre (fun _ _ => rfl)
      obtain ⟨M_1, hM1_pos, hM1_few, hM1_many⟩ := exists_dth_largest_pos s_b1.val sched.D hD_pos hpos_b1
      set ord_1 := availGates P K_real (sched.b_start 1) (sched.b_end 1)
      let idx_1 := ord_1.filter (fun u => replayPivot valid s₀ act_pre u ≤ M_1)
      let H_1 := ord_1.filter (fun u => M_1 < replayPivot valid s₀ act_pre u)
      have hord1_split : idx_1 ∪ H_1 = ord_1 := by
        ext u; simp only [idx_1, H_1, mem_union, mem_filter]; constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; rcases le_or_gt (replayPivot valid s₀ act_pre u) M_1 with hle | hgt
          · exact Or.inl ⟨h, hle⟩
          · exact Or.inr ⟨h, hgt⟩
      have hdisj_1 : Disjoint idx_1 H_1 := by
        rw [Finset.disjoint_left]; intro u h1 h2
        rw [mem_filter] at h1 h2; omega
      have hH1_card : H_1.card < sched.D := by
        have hinj : Set.InjOn (replayPivot valid s₀ act_pre) (H_1 : Set ℕ) := by
          intro u₁ hu₁ u₂ hu₂ heq
          have h1 := mem_filter.1 (mem_coe.1 hu₁)
          have h2 := mem_filter.1 (mem_coe.1 hu₂)
          unfold ord_1 availGates at h1 h2; rw [mem_filter, mem_Ico] at h1 h2
          exact replayPivot_inj valid s₀ act_pre (by omega) (by omega) rfl rfl heq
        have himg_sub : H_1.image (replayPivot valid s₀ act_pre) ⊆ s_b1.val.filter (fun a => M_1 < a) := by
          intro z hz
          obtain ⟨u, hu, rfl⟩ := mem_image.1 hz
          rw [mem_filter] at hu ⊢
          have h1 := hu.1; unfold ord_1 availGates at h1; rw [mem_filter, mem_Ico] at h1
          exact ⟨replayPivot_mem_after valid s₀ act_pre h1.1.2 (by omega) rfl, hu.2⟩
        have hcard_eq := Finset.card_image_of_injOn hinj
        exact lt_of_le_of_lt (hcard_eq ▸ Finset.card_le_card himg_sub) hM1_few
      let G_1 := idx_1.image (replayPivot valid s₀ act_pre)
      have hinj_idx1 : Set.InjOn (replayPivot valid s₀ act_pre) (idx_1 : Set ℕ) := by
        intro u₁ hu₁ u₂ hu₂ heq
        have h1 := mem_filter.1 (mem_coe.1 hu₁)
        have h2 := mem_filter.1 (mem_coe.1 hu₂)
        unfold ord_1 availGates at h1 h2; rw [mem_filter, mem_Ico] at h1 h2
        exact replayPivot_inj valid s₀ act_pre (by omega) (by omega) rfl rfl heq
      have hG1_card_eq : G_1.card = idx_1.card := Finset.card_image_of_injOn hinj_idx1
      have hord1_card : ord_1.card = sched.N_block 1 := sched.hb_card 1 hp1
      have hG1_lb : sched.L 1 * K_real / 2 ≤ (G_1.card : ℝ) := by
        have hsum_c : idx_1.card + H_1.card = sched.N_block 1 := by
          rw [← Finset.card_union_of_disjoint hdisj_1, hord1_split, hord1_card]
        have hN1_eq : (sched.N_block 1 : ℝ) = sched.L 1 * K_real := by
          rw [sched.hL_eq 1 hp1, div_mul_cancel₀ _ hK_pos.ne']
        have hD_q := sched_D_le_quarter_block hn hs_pos sched hp1
        have hH1_r : (H_1.card : ℝ) < (sched.D : ℝ) := by exact_mod_cast hH1_card
        have hsum_r : (G_1.card : ℝ) + (H_1.card : ℝ) = sched.L 1 * K_real := by
          rw [hG1_card_eq, ← hN1_eq]; exact_mod_cast hsum_c
        linarith only [hsum_r, hH1_r, hD_q]
      have hG1_ub : (G_1.card : ℝ) ≤ 2 * sched.L 1 * K_real := by
        have hle : idx_1.card ≤ sched.N_block 1 := by rw [← hord1_card]; exact card_le_card (filter_subset _ _)
        have hN1_eq : (sched.N_block 1 : ℝ) = sched.L 1 * K_real := by
          rw [sched.hL_eq 1 hp1, div_mul_cancel₀ _ hK_pos.ne']
        have hL1_pos := sched_L_pos sched hs_pos 1 hp1
        have hle_r : (G_1.card : ℝ) ≤ sched.L 1 * K_real := by
          rw [hG1_card_eq, ← hN1_eq]; exact_mod_cast hle
        linarith only [hle_r, mul_pos hL1_pos hK_pos]
      have hG1_pos : 0 < G_1.card := by
        have hL1_pos := sched_L_pos sched hs_pos 1 hp1
        have : (0 : ℝ) < (G_1.card : ℝ) := lt_of_lt_of_le (by positivity) hG1_lb
        exact_mod_cast this
      have hG1_card2 : G_1.card + G_1.card ≤ n := by
        have hle : G_1.card ≤ sched.N_block 1 := by
          rw [hG1_card_eq, ← hord1_card]; exact card_le_card (filter_subset _ _)
        have := sched.hN1_half; omega
      have hs_b1_sub_b2 : s_b1.val ⊆ s_b2_start.val :=
        replayPrefix_persists valid s₀ act_pre (sched.b_end 1) (sched.b_start 2) hb12 (by omega)
      have hG1_sub_b2 : G_1 ⊆ s_b2_start.val := by
        intro z hz
        obtain ⟨u, hu, rfl⟩ := mem_image.1 hz
        have h1 := (mem_filter.1 hu).1
        unfold ord_1 availGates at h1; rw [mem_filter, mem_Ico] at h1
        exact hs_b1_sub_b2 (replayPivot_mem_after valid s₀ act_pre h1.1.2 (by omega) rfl)
      have hG1_pos_M1 : ∀ z ∈ G_1, 0 < z ∧ z ≤ M_1 := by
        intro z hz
        obtain ⟨u, hu, rfl⟩ := mem_image.1 hz
        rw [mem_filter] at hu
        have h1 := hu.1; unfold ord_1 availGates at h1; rw [mem_filter, mem_Ico] at h1
        have hloss := havail_loss_lt_D u (sched.b_start 1) (sched.b_end 1) hb1_rg.1 (hb1_rg.2.2.trans le_rfl) hu.1
        have hlt : 0 + u < n := by omega
        have hpos := ord_gate_pos_of_avail (D := sched.D) valid (replayPrefix valid s₀ act_pre u (by omega)) hlt (by omega) (by simpa only [Nat.zero_add] using hloss)
        refine ⟨?_, hu.2⟩
        simp only [replayPivot, hlt, ↓reduceDIte]
        exact hpos.2.2
      have hM1_b2 : sched.D ≤ (s_b2_start.val.filter fun a => M_1 ≤ a).card :=
        hM1_many.trans (card_le_card (filter_subset_filter _ hs_b1_sub_b2))
      -- Run Preparation 1 on Block 2!
      let G_init : ℕ → Finset ℕ := fun _ => G_1
      obtain ⟨act_blk, M_law, r_1, pt_1, posSets_1, R_1, hs_blk, hM_blk, hr1_card, hx_1, hpack_1,
          hsmall_1, hatom_1, hself_1, hR1_nn, hR1_le, hpos1_spec, hact_blk, hdef_1, hrow_1⟩ :=
        run_prep_block_first_v4 valid hp_cut hn hs_pos sched G_init s_b2_start
          hG1_pos hG1_lb hG1_card2 hG1_sub_b2 hG1_pos_M1 hM1_b2
      -- Combine act_pre on [0, b_start 2) and act_blk on [b_start 2, b_end 2)
      let act := appendAct (sched.b_start 2) act_pre act_blk
      have hlen2 : sched.b_start 2 + (sched.b_end 2 - sched.b_start 2) = sched.b_end 2 := by omega
      let s_end := replayPrefix valid s₀ act (sched.b_end 2) (by omega)
      have hs_end_eq : s_end.val =
          (replayPrefix valid s_b2_start act_blk (sched.b_end 2 - sched.b_start 2) (by omega)).val := by
        have h1 := replayPrefix_congr_len valid s₀ act hlen2.symm (by omega) (by omega)
        have h2 := (replayPrefix_append_val valid s₀ act_pre act_blk (sched.b_start 2)
          (sched.b_end 2 - sched.b_start 2) (by omega) (by omega) (by omega)).symm
        have h3 := replayPrefix_cast_val (len := sched.b_end 2 - sched.b_start 2) valid (by omega : 0 + sched.b_start 2 = sched.b_start 2)
          (replayPrefix valid s₀ act_pre (sched.b_start 2) (by omega)) s_b2_start rfl act_blk (by omega) (by omega)
        exact h1.trans (h2.trans h3)
      have hact_isSome : ∀ u < sched.b_end 2, (act u).isSome = true ↔
          u ∈ (Icc 1 1).biUnion (fun p => (Icc 1 (prepLevels sched.d p)).biUnion (fun j => posSets_1 j)) := by
        intro u hu
        simp only [Icc_self, singleton_biUnion, prepLevels]
        dsimp only [act, appendAct]
        by_cases hlt : u < sched.b_start 2
        · simp only [hlt, ↓reduceIte, act_pre, Option.isSome_none, Bool.false_eq_true, false_iff]
          intro hmem
          obtain ⟨j, hj, hju⟩ := mem_biUnion.1 hmem
          have hW := (hpos1_spec j hj).2 _ hju
          unfold availGates at hW; rw [mem_filter, mem_Ico] at hW
          have ⟨hj1, hj2⟩ := mem_Icc.1 hj
          simp only [le_refl, ↓reduceIte] at hj2
          have hrg := sched.hw_range 1 hp1 (j - 1) (by unfold prepLevels; simp only [le_refl, ↓reduceIte]; omega)
          have h12 : sched.b_start (1 + 1) = sched.b_start 2 := rfl
          omega
        · simp only [hlt, ↓reduceIte]
          have h2 := hact_blk (u - sched.b_start 2) (by omega)
          rwa [show sched.b_start 2 + (u - sched.b_start 2) = u by omega] at h2
      have hR1_tot : (∑ p ∈ Icc 1 1, ∑ j ∈ Icc 1 (prepLevels sched.d p), R_1 j) ≤
          ∑ u ∈ (range (sched.b_end 2)).filter (fun u => act u = none),
            routeOrdinaryLoss valid s₀ act u := by
        simp only [Icc_self, sum_singleton, prepLevels, le_refl, ↓reduceIte]
        have hsp := routeOrdinaryLoss_append_split valid s₀ s_b2_start act_pre act_blk
          (sched.b_start 2) (sched.b_end 2 - sched.b_start 2) (by omega) (by omega) (by omega) rfl
        have hnn_pre : 0 ≤ ∑ u ∈ (range (sched.b_start 2)).filter (fun u => act_pre u = none),
            routeOrdinaryLoss valid s₀ act_pre u :=
          sum_nonneg fun u _ => routeOrdinaryLoss_nonneg valid s₀ act_pre u
        have hlen_sum : (∑ u ∈ (range (sched.b_end 2)).filter (fun u => act u = none),
            routeOrdinaryLoss valid s₀ act u) =
            ∑ u ∈ (range (sched.b_start 2 + (sched.b_end 2 - sched.b_start 2))).filter (fun u => act u = none),
              routeOrdinaryLoss valid s₀ act u := by rw [hlen2]
        rw [hlen_sum, ← hsp]
        linarith only [hR1_le, hnn_pre]
      have hG1_piv_eq : G_1 = idx_1.image (replayPivot valid s₀ act) := by
        apply Finset.image_congr; intro u hu
        have h1 := (mem_filter.1 hu).1; unfold ord_1 availGates at h1; rw [mem_filter, mem_Ico] at h1
        exact (replayPivot_append_left valid s₀ act_pre act_blk (by omega)).symm
      -- Now split by whether 1 < sched.g (need G 2 & H_2) or 1 = sched.g (only G 1 & H_1)
      by_cases h1lt : 1 < sched.g
      · -- Case 1 < sched.g: collect ord_2 from Block 2, merge with H_1, hold out top D at b_end 2
        have hp2 : (2 : ℕ) ∈ Icc 1 sched.g := mem_Icc.2 ⟨by omega, h1lt⟩
        have hpos_end : sched.D ≤ (s_end.val.filter fun a => 0 < a).card :=
          hpos_pivots_ge_D (sched.b_end 2) (by omega) (by omega) act (fun u hu => by
            dsimp only [act, appendAct]; simp only [show u < sched.b_start 2 by omega, ↓reduceIte, act_pre])
        obtain ⟨M_2, hM2_pos, hM2_few, hM2_many⟩ := exists_dth_largest_pos s_end.val sched.D hD_pos hpos_end
        have hM1_le_M2 : 2 ^ (sched.d 1) * M_1 ≤ M_2 := by
          apply dth_largest_ge_of_card hM2_few
          rw [hs_end_eq]; exact hM_blk
        have hM1_le_M2' : M_1 ≤ M_2 :=
          (Nat.le_mul_of_pos_left M_1 (Nat.one_le_pow _ _ (by omega))).trans hM1_le_M2
        set ord_2 := (availGates P K_real (sched.b_start 2) (sched.b_end 2)).filter (fun u => act u = none)
        set pool_2 := H_1 ∪ ord_2
        let idx_2 := pool_2.filter (fun u => replayPivot valid s₀ act u ≤ M_2)
        let H_2 := pool_2.filter (fun u => M_2 < replayPivot valid s₀ act u)
        have hpool2_split : idx_2 ∪ H_2 = pool_2 := by
          ext u; simp only [idx_2, H_2, mem_union, mem_filter]; constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro h; rcases le_or_gt (replayPivot valid s₀ act u) M_2 with hle | hgt
            · exact Or.inl ⟨h, hle⟩
            · exact Or.inr ⟨h, hgt⟩
        have hdisj_idx2_H2 : Disjoint idx_2 H_2 := by
          rw [Finset.disjoint_left]; intro u h1 h2; rw [mem_filter] at h1 h2; omega
        have hpool2_none : ∀ u ∈ pool_2, u < sched.b_end 2 ∧ act u = none := by
          intro u hu
          rcases mem_union.1 hu with h1 | h2
          · have hmem := (mem_filter.1 h1).1
            unfold ord_1 availGates at hmem; rw [mem_filter, mem_Ico] at hmem
            exact ⟨by omega, by dsimp only [act, appendAct]; simp only [show u < sched.b_start 2 by omega, ↓reduceIte, act_pre]⟩
          · rw [mem_filter] at h2
            have hmem := h2.1; unfold availGates at hmem; rw [mem_filter, mem_Ico] at hmem
            exact ⟨hmem.1.2, h2.2⟩
        have hinj_pool2 : Set.InjOn (replayPivot valid s₀ act) (pool_2 : Set ℕ) := by
          intro u₁ hu₁ u₂ hu₂ heq
          have h1 := hpool2_none u₁ (mem_coe.1 hu₁)
          have h2 := hpool2_none u₂ (mem_coe.1 hu₂)
          exact replayPivot_inj valid s₀ act (by omega) (by omega) h1.2 h2.2 heq
        have hH2_card : H_2.card < sched.D := by
          have himg : H_2.image (replayPivot valid s₀ act) ⊆ s_end.val.filter (fun a => M_2 < a) := by
            intro z hz
            obtain ⟨u, hu, rfl⟩ := mem_image.1 hz
            rw [mem_filter] at hu ⊢
            have hn := hpool2_none u hu.1
            exact ⟨replayPivot_mem_after valid s₀ act hn.1 (by omega) hn.2, hu.2⟩
          have hcard_eq : (H_2.image (replayPivot valid s₀ act)).card = H_2.card := Finset.card_image_of_injOn (hinj_pool2.mono (Finset.coe_subset.2 (filter_subset _ _)))
          exact lt_of_le_of_lt (hcard_eq ▸ Finset.card_le_card himg) hM2_few
        let G_2 := idx_2.image (replayPivot valid s₀ act)
        have hG2_card_eq : G_2.card = idx_2.card :=
          Finset.card_image_of_injOn (hinj_pool2.mono (Finset.coe_subset.2 (filter_subset _ _)))
        -- Lower & upper bounds on ord_2.card and G_2.card
        have hord2_lb : (sched.N_block 2 : ℝ) - sched.L 2 * K_real / 4 ≤ (ord_2.card : ℝ) := by
          have hcomp : availGates P K_real (sched.b_start 2) (sched.b_end 2) \ ord_2 ⊆
              (Icc 1 (prepLevels sched.d 1)).biUnion posSets_1 := by
            intro u hu
            rw [mem_sdiff] at hu
            have hrg := hu.1; unfold availGates at hrg; rw [mem_filter, mem_Ico] at hrg
            have hsome : (act u).isSome = true := by
              cases hact : act u with
              | none => exact absurd (mem_filter.2 ⟨hu.1, hact⟩) hu.2
              | some _ => rfl
            have hbi := (hact_isSome u hrg.1.2).1 hsome
            simpa [Icc_self, singleton_biUnion] using hbi
          have hsamp_card : ((Icc 1 (prepLevels sched.d 1)).biUnion posSets_1).card ≤
              ∑ j ∈ Icc 1 (prepLevels sched.d 1), poolSize K_real (sched.L 1) j := by
            refine (Finset.card_biUnion_le).trans ?_
            apply Finset.sum_le_sum; intro j hj
            simp only [prepLevels, le_refl, ↓reduceIte] at hj
            exact (hpos1_spec j hj).1.le
          have hsamp_r : ((((Icc 1 (prepLevels sched.d 1)).biUnion posSets_1).card : ℕ) : ℝ) ≤
              sched.L 2 * K_real / 4 := by
            have h1 : ((((Icc 1 (prepLevels sched.d 1)).biUnion posSets_1).card : ℕ) : ℝ) ≤
                ∑ j ∈ Icc 1 (prepLevels sched.d 1), (poolSize K_real (sched.L 1) j : ℝ) := by
              exact_mod_cast hsamp_card
            exact h1.trans (block_sampling_le_quarter hn hs_pos sched le_rfl h1lt)
          have hsdiff : (availGates P K_real (sched.b_start 2) (sched.b_end 2) \ ord_2).card + ord_2.card =
              sched.N_block 2 := by
            rw [Finset.card_sdiff_add_card_eq_card (filter_subset _ _), sched.hb_card 2 hp2]
          have hle_c : (availGates P K_real (sched.b_start 2) (sched.b_end 2) \ ord_2).card ≤
              ((Icc 1 (prepLevels sched.d 1)).biUnion posSets_1).card := Finset.card_le_card hcomp
          have hle_r : ((availGates P K_real (sched.b_start 2) (sched.b_end 2) \ ord_2).card : ℝ) ≤
              sched.L 2 * K_real / 4 := (Nat.cast_le.2 hle_c).trans hsamp_r
          have hsum_r : ((availGates P K_real (sched.b_start 2) (sched.b_end 2) \ ord_2).card : ℝ) + (ord_2.card : ℝ) =
              (sched.N_block 2 : ℝ) := by exact_mod_cast hsdiff
          linarith only [hle_r, hsum_r]
        have hdisj_H1_ord2 : Disjoint H_1 ord_2 := by
          rw [Finset.disjoint_left]; intro u h1 h2
          have ha := (mem_filter.1 h1).1; have hb := (mem_filter.1 h2).1
          unfold ord_1 availGates at ha; unfold availGates at hb
          rw [mem_filter, mem_Ico] at ha hb; omega
        have hG2_lb : sched.L 2 * K_real / 2 ≤ (G_2.card : ℝ) := by
          have hsum_c : idx_2.card + H_2.card = H_1.card + ord_2.card := by
            rw [← Finset.card_union_of_disjoint hdisj_idx2_H2, hpool2_split,
                Finset.card_union_of_disjoint hdisj_H1_ord2]
          have hN2_eq : (sched.N_block 2 : ℝ) = sched.L 2 * K_real := by
            rw [sched.hL_eq 2 hp2, div_mul_cancel₀ _ hK_pos.ne']
          have hD_q := sched_D_le_quarter_block hn hs_pos sched hp2
          have hH2_r : (H_2.card : ℝ) < (sched.D : ℝ) := by exact_mod_cast hH2_card
          have hsum_r : (G_2.card : ℝ) + (H_2.card : ℝ) = (H_1.card : ℝ) + (ord_2.card : ℝ) := by
            rw [hG2_card_eq]; exact_mod_cast hsum_c
          have hH1_nn : (0 : ℝ) ≤ (H_1.card : ℝ) := Nat.cast_nonneg _
          linarith only [hsum_r, hH2_r, hD_q, hord2_lb, hN2_eq, hH1_nn]
        have hG2_ub : (G_2.card : ℝ) ≤ 2 * sched.L 2 * K_real := by
          have hle : idx_2.card ≤ H_1.card + ord_2.card := by
            rw [← Finset.card_union_of_disjoint hdisj_H1_ord2]; exact card_le_card (filter_subset _ _)
          have hord2_le : ord_2.card ≤ sched.N_block 2 := by
            rw [← sched.hb_card 2 hp2]; exact card_le_card (filter_subset _ _)
          have hN2_eq : (sched.N_block 2 : ℝ) = sched.L 2 * K_real := by
            rw [sched.hL_eq 2 hp2, div_mul_cancel₀ _ hK_pos.ne']
          have hD_q := sched_D_le_quarter_block hn hs_pos sched hp2
          have hH1_r : (H_1.card : ℝ) < (sched.D : ℝ) := by exact_mod_cast hH1_card
          have hle_r : (G_2.card : ℝ) ≤ (H_1.card : ℝ) + (sched.N_block 2 : ℝ) := by
            rw [hG2_card_eq]
            have : idx_2.card ≤ H_1.card + sched.N_block 2 := hle.trans (Nat.add_le_add_left hord2_le _)
            exact_mod_cast this
          linarith only [hle_r, hH1_r, hD_q, hN2_eq]
        have hG2_pos : 0 < G_2.card := by
          have hL2_pos := sched_L_pos sched hs_pos 2 hp2
          have : (0 : ℝ) < (G_2.card : ℝ) := lt_of_lt_of_le (by positivity) hG2_lb
          exact_mod_cast this
        -- Assemble G_fn, idx_fn for m_blk = 2
        let G_fn : ℕ → Finset ℕ := fun p => if p = 1 then G_1 else if p = 2 then G_2 else ∅
        let idx_fn : ℕ → Finset ℕ := fun p => if p = 1 then idx_1 else if p = 2 then idx_2 else ∅
        let pt_1' : PreparationTrace (originalMixtures G_fn) sched.d 1 r_1.out :=
          pt_1.congrSources (fun i hi => by
            have hi1 : i = 1 := by rw [mem_Icc] at hi; omega
            subst hi1; simp [originalMixtures, G_init, G_fn])
        have hdisj_idx12 : Disjoint idx_1 idx_2 := by
          rw [Finset.disjoint_left]; intro u h1 h2
          have h2' := (mem_filter.1 h2).1
          rcases mem_union.1 h2' with hH | ho2
          · exact Finset.disjoint_left.1 hdisj_1 h1 hH
          · have ha := (mem_filter.1 h1).1; have hb := (mem_filter.1 ho2).1
            unfold ord_1 availGates at ha; unfold availGates at hb
            rw [mem_filter, mem_Ico] at ha hb; omega
        have hdisj_idx1_H2 : Disjoint idx_1 H_2 := by
          rw [Finset.disjoint_left]; intro u h1 h2
          have h2' := (mem_filter.1 h2).1
          rcases mem_union.1 h2' with hH | ho2
          · exact Finset.disjoint_left.1 hdisj_1 h1 hH
          · have ha := (mem_filter.1 h1).1; have hb := (mem_filter.1 ho2).1
            unfold ord_1 availGates at ha; unfold availGates at hb
            rw [mem_filter, mem_Ico] at ha hb; omega
        have hG2_card_sum : G_2.card + G_1.card ≤ n := by
          have hsub : idx_1 ∪ idx_2 ⊆ availGates P K_real sched.D p_cut := by
            intro u hu
            rcases mem_union.1 hu with h1 | h2
            · have hmem := (mem_filter.1 h1).1
              unfold ord_1 availGates at hmem; unfold availGates; rw [mem_filter, mem_Ico] at hmem ⊢
              exact ⟨⟨by omega, by omega⟩, hmem.2⟩
            · rcases mem_union.1 (mem_filter.1 h2).1 with hH | ho2
              · have hmem := (mem_filter.1 hH).1
                unfold ord_1 availGates at hmem; unfold availGates; rw [mem_filter, mem_Ico] at hmem ⊢
                exact ⟨⟨by omega, by omega⟩, hmem.2⟩
              · have hmem := (mem_filter.1 ho2).1
                unfold availGates at hmem ⊢; rw [mem_filter, mem_Ico] at hmem ⊢
                exact ⟨⟨by omega, by omega⟩, hmem.2⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hdisj_idx12] at hle
          have hav_le : (availGates P K_real sched.D p_cut).card ≤ n := by
            unfold availGates
            exact (card_filter_le _ _).trans (by rw [Nat.card_Ico]; omega)
          omega
        refine ⟨act, G_fn, idx_fn, H_2, M_2, M_law, r_1, pt_1', fun _ => posSets_1, fun _ => R_1,
          ?_, hact_isSome, ?_, ?_, ?_, hH2_card, ?_, ?_, ?_, hM2_many,
          by simpa using hr1_card, ?_, hpack_1, hsmall_1, hatom_1, hself_1,
          ?_, hR1_tot, ?_, ?_⟩
        · intro p hp j hj
          have hp1' : p = 1 := by rw [mem_Icc] at hp; omega
          subst hp1'; simp only [prepLevels, le_refl, ↓reduceIte] at hj
          exact hpos1_spec j hj
        · intro p hp q hq hne
          rw [mem_coe, mem_Icc] at hp hq
          simp only [h1lt, ↓reduceIte] at hp hq
          have hp12 : p = 1 ∨ p = 2 := by omega
          have hq12 : q = 1 ∨ q = 2 := by omega
          rcases hp12 with rfl | rfl <;> rcases hq12 with rfl | rfl
          · exact absurd rfl hne
          · simpa [Function.onFun, idx_fn] using hdisj_idx12
          · simpa [Function.onFun, idx_fn] using hdisj_idx12.symm
          · exact absurd rfl hne
        · intro p hp
          simp only [h1lt, ↓reduceIte, mem_Icc] at hp
          rcases (show p = 1 ∨ p = 2 by omega) with rfl | rfl
          · simpa [idx_fn] using hdisj_idx1_H2
          · simpa [idx_fn] using hdisj_idx2_H2
        · simp only [h1lt, ↓reduceIte]
          have hI12 : Icc 1 2 = ({1, 2} : Finset ℕ) := by ext x; simp; omega
          rw [hI12, biUnion_insert, singleton_biUnion]
          simp only [idx_fn, ↓reduceIte, show (2 : ℕ) ≠ 1 by omega]
          rw [Finset.union_assoc, hpool2_split, ← Finset.union_assoc, hord1_split]
          ext u; simp only [mem_union, mem_filter, mem_biUnion, mem_insert, mem_singleton, ord_1, ord_2]
          constructor
          · rintro (h1 | ⟨h2, h2n⟩)
            · refine ⟨⟨1, Or.inl rfl, h1⟩, ?_⟩
              unfold availGates at h1; rw [mem_filter, mem_Ico] at h1
              dsimp only [act, appendAct]; simp only [show u < sched.b_start 2 by omega, ↓reduceIte, act_pre]
            · exact ⟨⟨2, Or.inr rfl, h2⟩, h2n⟩
          · rintro ⟨⟨p, rfl | rfl, hp_mem⟩, hnone⟩
            · exact Or.inl hp_mem
            · exact Or.inr ⟨hp_mem, hnone⟩
        · intro p hp
          simp only [h1lt, ↓reduceIte, mem_Icc] at hp
          rcases (show p = 1 ∨ p = 2 by omega) with rfl | rfl
          · simp only [G_fn, idx_fn, ↓reduceIte]
            refine ⟨hG1_piv_eq, hG1_card_eq, hG1_lb, hG1_ub, hG1_pos,
              hG1_sub_b2.trans (by rw [hs_end_eq]; exact hs_blk),
              fun z hz => ⟨(hG1_pos_M1 z hz).1, (hG1_pos_M1 z hz).2.trans hM1_le_M2'⟩⟩
          · simp only [G_fn, idx_fn, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
            refine ⟨rfl, hG2_card_eq, hG2_lb, hG2_ub, hG2_pos, ?_, ?_⟩
            · intro z hz
              obtain ⟨u, hu, rfl⟩ := mem_image.1 hz
              have hn := hpool2_none u (mem_filter.1 hu).1
              exact replayPivot_mem_after valid s₀ act hn.1 (by omega) hn.2
            · intro z hz
              obtain ⟨u, hu, rfl⟩ := mem_image.1 hz
              rw [mem_filter] at hu
              refine ⟨?_, hu.2⟩
              rcases mem_union.1 hu.1 with hH | ho2
              · have h1 := (mem_filter.1 hH).1
                have hloss := havail_loss_lt_D u (sched.b_start 1) (sched.b_end 1) hb1_rg.1 hb1_rg.2.2 h1
                unfold ord_1 availGates at h1; rw [mem_filter, mem_Ico] at h1
                have hlt : 0 + u < n := by omega
                have hpos := ord_gate_pos_of_avail (D := sched.D) valid (replayPrefix valid s₀ act u (by omega)) hlt (by omega) (by simpa only [Nat.zero_add] using hloss)
                simp only [replayPivot, hlt, ↓reduceDIte]; exact hpos.2.2
              · have h2 := (mem_filter.1 ho2).1
                have hloss := havail_loss_lt_D u (sched.b_start 2) (sched.b_end 2) hb2_rg.1 hb2_rg.2.2 h2
                unfold availGates at h2; rw [mem_filter, mem_Ico] at h2
                have hlt : 0 + u < n := by omega
                have hpos := ord_gate_pos_of_avail (D := sched.D) valid (replayPrefix valid s₀ act u (by omega)) hlt (by omega) (by simpa only [Nat.zero_add] using hloss)
                simp only [replayPivot, hlt, ↓reduceDIte]; exact hpos.2.2
        · intro p hp q hq hne
          rw [mem_coe, mem_Icc] at hp hq; simp only [h1lt, ↓reduceIte] at hp hq
          have hdisj_G12 : Disjoint G_1 G_2 := by
            rw [hG1_piv_eq, Finset.disjoint_left]
            intro z hz1 hz2
            obtain ⟨u₁, hu₁, rfl⟩ := mem_image.1 hz1
            obtain ⟨u₂, hu₂, heq⟩ := mem_image.1 hz2
            have h1 := (mem_filter.1 hu₁).1; unfold ord_1 availGates at h1; rw [mem_filter, mem_Ico] at h1
            have hn1 : act u₁ = none := by dsimp only [act, appendAct]; simp only [show u₁ < sched.b_start 2 by omega, ↓reduceIte, act_pre]
            have hn2 := hpool2_none u₂ (mem_filter.1 hu₂).1
            have hEq := replayPivot_inj valid s₀ act (by omega) (by omega) hn2.2 hn1 heq
            subst hEq
            exact Finset.disjoint_left.1 hdisj_idx12 hu₁ hu₂
          rcases (show p = 1 ∨ p = 2 by omega) with rfl | rfl <;>
            rcases (show q = 1 ∨ q = 2 by omega) with rfl | rfl
          · exact absurd rfl hne
          · simpa [Function.onFun, G_fn] using hdisj_G12
          · simpa [Function.onFun, G_fn] using hdisj_G12.symm
          · exact absurd rfl hne
        · intro p hp
          simp only [h1lt, ↓reduceIte, mem_Icc] at hp
          rcases (show p = 1 ∨ p = 2 by omega) with rfl | rfl
          · simpa [G_fn] using hG1_card2
          · simpa [G_fn] using hG2_card_sum
        · obtain ⟨x_out, hxa, hxb⟩ := hx_1
          refine ⟨x_out, hxa, fun a => ?_⟩
          have hb := hxb a
          exact ⟨by rw [hs_end_eq]; exact hb.1, hb.2.1, hb.2.2.trans hM1_le_M2⟩
        · intro p hp j hj
          have hp1' : p = 1 := by rw [mem_Icc] at hp; omega
          subst hp1'; simp only [prepLevels, le_refl, ↓reduceIte] at hj; exact hR1_nn j hj
        · intro p hp
          have hp1' : p = 1 := by rw [mem_Icc] at hp; omega
          subst hp1'; simpa [prepLevels] using hdef_1
        · intro h hh tr htr
          rw [pt_1.congrSources_taggedRows _ h] at htr
          have hr := hrow_1 h hh tr htr
          refine ⟨by rw [mem_Icc, hr.1]; omega, hr.2.1, ?_, hr.2.2.2.1, hr.2.2.2.2.1, ?_⟩
          · rw [hr.1]; unfold prepLevels; simp; exact hr.2.2.1
          · rw [hr.1]; exact hr.2.2.2.2.2
      · -- Case ¬ 1 < sched.g (so sched.g = 1, m_blk = 1)
        let G_fn : ℕ → Finset ℕ := fun p => if p = 1 then G_1 else ∅
        let idx_fn : ℕ → Finset ℕ := fun p => if p = 1 then idx_1 else ∅
        let pt_1' : PreparationTrace (originalMixtures G_fn) sched.d 1 r_1.out :=
          pt_1.congrSources (fun i hi => by
            have hi1 : i = 1 := by rw [mem_Icc] at hi; omega
            subst hi1; simp [originalMixtures, G_init, G_fn])
        have hM1_le_pow : M_1 ≤ 2 ^ (sched.d 1) * M_1 :=
          Nat.le_mul_of_pos_left M_1 (Nat.one_le_pow _ _ (by omega))
        refine ⟨act, G_fn, idx_fn, H_1, 2 ^ (sched.d 1) * M_1, M_law, r_1, pt_1',
          fun _ => posSets_1, fun _ => R_1,
          ?_, hact_isSome, ?_, ?_, ?_, hH1_card, ?_, ?_, ?_, by rw [hs_end_eq]; exact hM_blk,
          by simpa using hr1_card, ?_, hpack_1, hsmall_1, hatom_1, hself_1,
          ?_, hR1_tot, ?_, ?_⟩
        · intro p hp j hj
          have hp1' : p = 1 := by rw [mem_Icc] at hp; omega
          subst hp1'; simp only [prepLevels, le_refl, ↓reduceIte] at hj; exact hpos1_spec j hj
        · intro p hp q hq hne
          rw [mem_coe, mem_Icc] at hp hq; simp only [h1lt, ↓reduceIte] at hp hq; omega
        · intro p hp
          simp only [h1lt, ↓reduceIte, mem_Icc] at hp
          have hp1' : p = 1 := by omega
          subst hp1'; simpa [idx_fn] using hdisj_1
        · simp only [h1lt, ↓reduceIte, Icc_self, singleton_biUnion, idx_fn, ↓reduceIte]
          rw [hord1_split]
          ext u; simp only [mem_filter, ord_1]
          constructor
          · intro h1; refine ⟨h1, ?_⟩
            unfold availGates at h1; rw [mem_filter, mem_Ico] at h1
            dsimp only [act, appendAct]; simp only [show u < sched.b_start 2 by omega, ↓reduceIte, act_pre]
          · exact fun h => h.1
        · intro p hp
          simp only [h1lt, ↓reduceIte, mem_Icc] at hp
          have hp1' : p = 1 := by omega
          subst hp1'; simp only [G_fn, idx_fn, ↓reduceIte]
          refine ⟨hG1_piv_eq, hG1_card_eq, hG1_lb, hG1_ub, hG1_pos,
            hG1_sub_b2.trans (by rw [hs_end_eq]; exact hs_blk),
            fun z hz => ⟨(hG1_pos_M1 z hz).1, (hG1_pos_M1 z hz).2.trans hM1_le_pow⟩⟩
        · intro p hp q hq hne
          rw [mem_coe, mem_Icc] at hp hq; simp only [h1lt, ↓reduceIte] at hp hq; omega
        · intro p hp
          simp only [h1lt, ↓reduceIte, mem_Icc] at hp
          have hp1' : p = 1 := by omega
          subst hp1'; simpa [G_fn] using hG1_card2
        · obtain ⟨x_out, hxa, hxb⟩ := hx_1
          exact ⟨x_out, hxa, fun a => ⟨by rw [hs_end_eq]; exact (hxb a).1, (hxb a).2.1, (hxb a).2.2⟩⟩
        · intro p hp j hj
          have hp1' : p = 1 := by rw [mem_Icc] at hp; omega
          subst hp1'; simp only [prepLevels, le_refl, ↓reduceIte] at hj; exact hR1_nn j hj
        · intro p hp
          have hp1' : p = 1 := by rw [mem_Icc] at hp; omega
          subst hp1'; simpa [prepLevels] using hdef_1
        · intro h hh tr htr
          rw [pt_1.congrSources_taggedRows _ h] at htr
          have hr := hrow_1 h hh tr htr
          refine ⟨by rw [mem_Icc, hr.1]; omega, hr.2.1, ?_, hr.2.2.2.1, hr.2.2.2.2.1, ?_⟩
          · rw [hr.1]; unfold prepLevels; simp; exact hr.2.2.1
          · rw [hr.1]; exact hr.2.2.2.2.2
    · -- Inductive step: k = m + 1 with 1 ≤ m and m + 1 ≤ sched.g
      have hm1 : 1 ≤ m := by omega
      have hmlt : m < sched.g := by omega
      obtain ⟨act_prev, G_prev, idx_prev, H_prev, M_prev, M_law_prev, r_prev, pt_prev, posSets_prev, R_prev,
          hpos_prev, hact_prev, hdisj_idx_prev, hdisj_H_prev, hunion_prev, hH_prev_card, hG_prev_spec,
          hdisj_G_prev, hG_card_prev, hM_prev, hr_prev_card, hx_prev, _, hsmall_prev, hatom_prev, _,
          hR_prev_nn, hR_prev_le, hdef_prev, hrow_prev⟩ := ih hm1 hmlt.le hpos_pivots_ge_D
      simp only [hmlt, ↓reduceIte] at hdisj_idx_prev hdisj_H_prev hunion_prev hG_prev_spec hdisj_G_prev hG_card_prev
      -- Block m + 2 = [b_start (m + 2), b_end (m + 2))
      have hbm1_rg := sched.hb_range (m + 1) (mem_Icc.2 ⟨by omega, by omega⟩)
      have hbm2_rg := sched.hb_range (m + 2) (mem_Icc.2 ⟨by omega, by omega⟩)
      have hmono_b : sched.b_end (m + 1) ≤ sched.b_start (m + 2) := sched.hb_mono (m + 1) (mem_Icc.2 ⟨by omega, by omega⟩)
      set len_prev := sched.b_end (m + 1)
      set gap := sched.b_start (m + 2) - sched.b_end (m + 1)
      let s_prev := replayPrefix valid s₀ act_prev len_prev (by omega)
      let s_gap := replayOrd valid s_prev gap (by omega)
      have hgap_eq : 0 + len_prev + gap = sched.b_start (m + 2) := by omega
      let s_blk : Reach P (sched.b_start (m + 2)) := ⟨s_gap.val, hgap_eq ▸ s_gap.property⟩
      have hs_prev_sub_blk : s_prev.val ⊆ s_blk.val := replayOrd_mono valid s_prev gap (by omega)
      have hG1_sp := hG_prev_spec 1 (mem_Icc.2 ⟨le_rfl, by omega⟩)
      have hGmp_sp := hG_prev_spec (m + 1) (mem_Icc.2 ⟨by omega, le_rfl⟩)
      have hcard_prev' : Fintype.card r_prev.out.A =
          poolSize K_real (sched.L (m + 1 - 1))
            (if m + 1 = 2 then sched.d 1 else sched.d (m + 1 - 1) + 1) := by
        have hjm : (if m = 1 then sched.d 1 else sched.d m + 1) =
            (if m + 1 = 2 then sched.d 1 else sched.d (m + 1 - 1) + 1) := by
          simp only [Nat.add_sub_cancel]; split_ifs <;> omega
        simpa [Nat.add_sub_cancel, hjm] using hr_prev_card.2.1
      have hsmall_prev' : ∀ U : Finset ℤ, U.card < sched.D →
          setMass r_prev.out.w r_prev.out.x U ≤
            16 * ((U.card : ℝ) + (canonB0 K_real (sched.L (m + 1 - 1)) : ℝ)) /
              (poolSize K_real (sched.L (m + 1 - 1))
                (if m + 1 = 2 then sched.d 1 else sched.d (m + 1 - 1) + 1) : ℝ) := by
        have hjm : (if m = 1 then sched.d 1 else sched.d m + 1) =
            (if m + 1 = 2 then sched.d 1 else sched.d (m + 1 - 1) + 1) := by
          simp only [Nat.add_sub_cancel]; split_ifs <;> omega
        simpa [Nat.add_sub_cancel, hjm] using hsmall_prev
      have hatom_prev' : ∀ z : ℤ, OriginalOuter.atom r_prev.out.w r_prev.out.x z ≤
          (canonBMult (2 * poolSize K_real (sched.L (m + 1 - 1))
              (if m + 1 = 2 then sched.d 1 else sched.d (m + 1 - 1) + 1)) : ℝ) /
            (poolSize K_real (sched.L (m + 1 - 1))
              (if m + 1 = 2 then sched.d 1 else sched.d (m + 1 - 1) + 1) : ℝ) := by
        have hjm : (if m = 1 then sched.d 1 else sched.d m + 1) =
            (if m + 1 = 2 then sched.d 1 else sched.d (m + 1 - 1) + 1) := by
          simp only [Nat.add_sub_cancel]; split_ifs <;> omega
        simpa [Nat.add_sub_cancel, hjm] using hatom_prev
      -- Run Preparation m + 1 on Block m + 2!
      obtain ⟨act_blk, M_law_next, r_next, pt_next, posSets_m1, R_m1, hs_blk, hM_blk, hr_next_card,
          hx_next, hpack_next, hsmall_next, hatom_next, hself_next, hR_m1_nn, hR_m1_le, hpos_m1,
          hact_blk, hdef_m1, hrow_m1⟩ :=
        run_prep_block_next_v4 (p := m + 1) valid hp_cut hn hs_pos sched (by omega) hkg
          G_prev s_blk hG1_sp.2.2.2.2.1 hGmp_sp.2.2.2.2.1 hG1_sp.2.2.1 hGmp_sp.2.2.1
          (hG_card_prev (m + 1) (mem_Icc.2 ⟨by omega, le_rfl⟩))
          (hG1_sp.2.2.2.2.2.1.trans hs_prev_sub_blk) (hGmp_sp.2.2.2.2.2.1.trans hs_prev_sub_blk)
          hG1_sp.2.2.2.2.2.2 hGmp_sp.2.2.2.2.2.2
          (hM_prev.trans (card_le_card (filter_subset_filter _ hs_prev_sub_blk)))
          r_prev (by simpa [Nat.add_sub_cancel] using pt_prev)
          hcard_prev'
          (by obtain ⟨xp, hxa, hxb⟩ := hx_prev
              exact ⟨xp, hxa, fun a => ⟨hs_prev_sub_blk (hxb a).1, (hxb a).2.1, (hxb a).2.2⟩⟩)
          hsmall_prev' hatom_prev'
      -- Glue act_prev ++ gap(none) ++ act_blk
      set len_blk := sched.b_end (m + 2) - sched.b_start (m + 2)
      let act_tail := appendAct gap (fun _ => none) act_blk
      let act := appendAct len_prev act_prev act_tail
      have hlen_tot : len_prev + (gap + len_blk) = sched.b_end (m + 2) := by omega
      let s_end := replayPrefix valid s₀ act (sched.b_end (m + 2)) (by omega)
      have hs_end_eq : s_end.val = (replayPrefix valid s_blk act_blk len_blk (by omega)).val := by
        have h1 := replayPrefix_congr_len valid s₀ act hlen_tot.symm (by omega) (by omega)
        have h2 := (replayPrefix_append_val valid s₀ act_prev act_tail len_prev (gap + len_blk)
          (by omega) (by omega) (by omega)).symm
        have h3 := (replayPrefix_append_val valid s_prev (fun _ => none) act_blk gap len_blk
          (by omega) (by omega) (by omega)).symm
        have h4 := replayPrefix_cast_val (len := sched.b_end (m + 2) - sched.b_start (m + 2)) valid hgap_eq
          (replayPrefix valid s_prev (fun _ => none) gap (by omega)) s_blk rfl act_blk (by omega) (by omega)
        exact h1.trans (h2.trans (h3.trans h4))
      have hs_prev_sub_end : s_prev.val ⊆ s_end.val := by
        rw [hs_end_eq]; exact hs_prev_sub_blk.trans hs_blk
      let posSets_new : ℕ → ℕ → Finset ℕ := fun p j => if p = m + 1 then posSets_m1 j else posSets_prev p j
      let R_new : ℕ → ℕ → ℝ := fun p j => if p = m + 1 then R_m1 j else R_prev p j
      have hpos_new_spec : ∀ p ∈ Icc 1 (m + 1), ∀ j ∈ Icc 1 (prepLevels sched.d p),
          (posSets_new p j).card = poolSize K_real (sched.L p) j ∧
          ∀ u ∈ posSets_new p j, u ∈ availGates P K_real (sched.w_start p (j - 1)) (sched.w_end p (j - 1)) := by
        intro p hp j hj
        dsimp only [posSets_new]
        split_ifs with hpm
        · subst hpm
          have hpl : prepLevels sched.d (m + 1) = sched.d (m + 1) + 1 := by
            unfold prepLevels; split_ifs <;> omega
          rw [hpl] at hj; exact hpos_m1 j hj
        · exact hpos_prev p (mem_Icc.2 ⟨(mem_Icc.1 hp).1, by have := (mem_Icc.1 hp).2; omega⟩) j hj
      have hact_new_isSome : ∀ u < sched.b_end (m + 2), (act u).isSome = true ↔
          u ∈ (Icc 1 (m + 1)).biUnion (fun p => (Icc 1 (prepLevels sched.d p)).biUnion (posSets_new p)) := by
        intro u hu
        have hm12_s : sched.b_start (m + 1 + 1) = sched.b_start (m + 2) := rfl
        have hm12_e : sched.b_end (m + 1 + 1) = sched.b_end (m + 2) := rfl
        have hbi : (Icc 1 (m + 1)).biUnion (fun p => (Icc 1 (prepLevels sched.d p)).biUnion (posSets_new p)) =
            (Icc 1 (sched.d (m + 1) + 1)).biUnion posSets_m1 ∪
              (Icc 1 m).biUnion (fun p => (Icc 1 (prepLevels sched.d p)).biUnion (posSets_prev p)) := by
          rw [show Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) by ext x; simp; omega, biUnion_insert]
          congr 1
          · have hpl : prepLevels sched.d (m + 1) = sched.d (m + 1) + 1 := by
              unfold prepLevels; split_ifs <;> omega
            rw [hpl]; simp [posSets_new]
          · apply biUnion_congr rfl; intro p hp
            have hne : p ≠ m + 1 := by have := (mem_Icc.1 hp).2; omega
            simp [posSets_new, hne]
        rw [hbi, mem_union]
        dsimp only [act, appendAct]
        by_cases h1 : u < len_prev
        · simp only [h1, ↓reduceIte, hact_prev u h1]
          refine ⟨Or.inr, ?_⟩
          rintro (hm1' | hpr)
          · exfalso
            obtain ⟨j, hj, hju⟩ := mem_biUnion.1 hm1'
            have hW := (hpos_m1 j hj).2 _ hju
            unfold availGates at hW; rw [mem_filter, mem_Ico] at hW
            have hrg := sched.hw_range (m + 1) (mem_Icc.2 ⟨by omega, hkg⟩) (j - 1)
              (by unfold prepLevels; split_ifs <;> have ⟨hj1, hj2⟩ := mem_Icc.1 hj <;> omega)
            omega
          · exact hpr
        · simp only [h1, ↓reduceIte]
          dsimp only [act_tail, appendAct]
          by_cases h2 : u - len_prev < gap
          · simp only [h2, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, false_iff, not_or]
            refine ⟨?_, ?_⟩
            · intro hm1'
              obtain ⟨j, hj, hju⟩ := mem_biUnion.1 hm1'
              have hW := (hpos_m1 j hj).2 _ hju
              unfold availGates at hW; rw [mem_filter, mem_Ico] at hW
              have hrg := sched.hw_range (m + 1) (mem_Icc.2 ⟨by omega, hkg⟩) (j - 1)
                (by unfold prepLevels; split_ifs <;> have ⟨hj1, hj2⟩ := mem_Icc.1 hj <;> omega)
              omega
            · intro hpr
              obtain ⟨p, hp, hpu⟩ := mem_biUnion.1 hpr
              obtain ⟨j, hj, hju⟩ := mem_biUnion.1 hpu
              have hW := (hpos_prev p hp j hj).2 _ hju
              unfold availGates at hW; rw [mem_filter, mem_Ico] at hW
              have hrg := sched.hw_range p (mem_Icc.2 ⟨(mem_Icc.1 hp).1, by have := (mem_Icc.1 hp).2; omega⟩) (j - 1)
                (by have ⟨hj1, hj2⟩ := mem_Icc.1 hj; omega)
              have hbe : sched.b_end (p + 1) ≤ sched.b_end (m + 1) := by
                by_cases heq : p = m
                · subst heq; exact le_rfl
                · have hle := sched_b_end_le_b_start sched (p := p + 1) (q := m + 1)
                    (by have := (mem_Icc.1 hp).1; omega) (by have := (mem_Icc.1 hp).2; omega) (by omega)
                  have := hbm1_rg.2.1; omega
              omega
          · simp only [h2, ↓reduceIte]
            have hblk := hact_blk (u - len_prev - gap) (by omega)
            rw [show sched.b_start (m + 2) + (u - len_prev - gap) = u by omega] at hblk
            rw [hblk]
            refine ⟨Or.inl, ?_⟩
            rintro (hm1' | hpr)
            · exact hm1'
            · exfalso
              obtain ⟨p, hp, hpu⟩ := mem_biUnion.1 hpr
              obtain ⟨j, hj, hju⟩ := mem_biUnion.1 hpu
              have hW := (hpos_prev p hp j hj).2 _ hju
              unfold availGates at hW; rw [mem_filter, mem_Ico] at hW
              have hrg := sched.hw_range p (mem_Icc.2 ⟨(mem_Icc.1 hp).1, by have := (mem_Icc.1 hp).2; omega⟩) (j - 1)
                (by have ⟨hj1, hj2⟩ := mem_Icc.1 hj; omega)
              have hbe : sched.b_end (p + 1) ≤ sched.b_end (m + 1) := by
                by_cases heq : p = m
                · subst heq; exact le_rfl
                · have hle := sched_b_end_le_b_start sched (p := p + 1) (q := m + 1)
                    (by have := (mem_Icc.1 hp).1; omega) (by have := (mem_Icc.1 hp).2; omega) (by omega)
                  have := hbm1_rg.2.1; omega
              omega
      have hR_new_tot : (∑ p ∈ Icc 1 (m + 1), ∑ j ∈ Icc 1 (prepLevels sched.d p), R_new p j) ≤
          ∑ u ∈ (range (sched.b_end (m + 2))).filter (fun u => act u = none),
            routeOrdinaryLoss valid s₀ act u := by
        rw [show Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) by ext x; simp; omega, sum_insert (by simp)]
        have hsum_pr : ∑ p ∈ Icc 1 m, ∑ j ∈ Icc 1 (prepLevels sched.d p), R_new p j =
            ∑ p ∈ Icc 1 m, ∑ j ∈ Icc 1 (prepLevels sched.d p), R_prev p j := by
          apply sum_congr rfl; intro p hp
          have hne : p ≠ m + 1 := by have := (mem_Icc.1 hp).2; omega
          simp [R_new, hne]
        rw [hsum_pr]
        have hpl : prepLevels sched.d (m + 1) = sched.d (m + 1) + 1 := by
          unfold prepLevels; split_ifs <;> omega
        rw [hpl]; simp only [R_new, ↓reduceIte]
        have hlen_sum : (∑ u ∈ (range (sched.b_end (m + 2))).filter (fun u => act u = none),
            routeOrdinaryLoss valid s₀ act u) =
            ∑ u ∈ (range (len_prev + (gap + len_blk))).filter (fun u => act u = none),
              routeOrdinaryLoss valid s₀ act u := by rw [hlen_tot]
        have hsp1 := routeOrdinaryLoss_append_split valid s₀ s_prev act_prev act_tail
          len_prev (gap + len_blk) (by omega) (by omega) (by omega) rfl
        have hsp2 := routeOrdinaryLoss_append_split valid s_prev s_blk (fun _ => none) act_blk
          gap len_blk hgap_eq.symm (by omega) (by omega) rfl
        have hnn_gap : 0 ≤ ∑ u ∈ (range gap).filter (fun _ => (none : Option (ℕ × ℕ)) = none),
            routeOrdinaryLoss valid s_prev (fun _ => none) u :=
          sum_nonneg fun u _ => routeOrdinaryLoss_nonneg valid s_prev (fun _ => none) u
        rw [hlen_sum, ← hsp1, ← hsp2]
        linarith only [hR_prev_le, hR_m1_le, hnn_gap]
      have hprev_ord_lt : ∀ u ∈ (Icc 1 (m + 1)).biUnion idx_prev ∪ H_prev, u < len_prev ∧ act_prev u = none := by
        intro u hu
        rw [hunion_prev, mem_filter] at hu
        obtain ⟨p, hp, hpu⟩ := mem_biUnion.1 hu.1
        unfold availGates at hpu; rw [mem_filter, mem_Ico] at hpu
        have hbe : sched.b_end p ≤ sched.b_end (m + 1) := by
          by_cases heq : p = m + 1
          · subst heq; exact le_rfl
          · have hle := sched_b_end_le_b_start sched (p := p) (q := m + 1)
              (mem_Icc.1 hp).1 (by have := (mem_Icc.1 hp).2; omega) (by omega)
            have := hbm1_rg.2.1; omega
        exact ⟨by omega, hu.2⟩
      have hG_prev_piv : ∀ p ∈ Icc 1 (m + 1), G_prev p = (idx_prev p).image (replayPivot valid s₀ act) := by
        intro p hp
        rw [(hG_prev_spec p hp).1]
        apply Finset.image_congr; intro u hu
        have hlt := (hprev_ord_lt u (mem_union_left _ (mem_biUnion.2 ⟨p, hp, hu⟩))).1
        exact (replayPivot_append_left valid s₀ act_prev act_tail hlt.le).symm
      have hR_new_nn : ∀ p ∈ Icc 1 (m + 1), ∀ j ∈ Icc 1 (prepLevels sched.d p), 0 ≤ R_new p j := by
        intro p hp j hj
        dsimp only [R_new]
        split_ifs with hpm
        · subst hpm
          have hpl : prepLevels sched.d (m + 1) = sched.d (m + 1) + 1 := by
            unfold prepLevels; split_ifs <;> omega
          rw [hpl] at hj; exact hR_m1_nn j hj
        · exact hR_prev_nn p (mem_Icc.2 ⟨(mem_Icc.1 hp).1, by have := (mem_Icc.1 hp).2; omega⟩) j hj
      have hdef_new : ∀ p ∈ Icc 1 (m + 1),
          (∀ j ∈ Icc 1 (prepLevels sched.d p), ∀ u ∈ posSets_new p j,
            2 * K_real - (P.loss ⊤ u : ℝ) ≤
              thetaLevel K_real (sched.L p) (canonWold K_real sched.L sched.d p j) j * K_real) ∨
          (∃ j0 < prepLevels sched.d p,
            isDeficient P (availGates P K_real (sched.w_start p j0) (sched.w_end p j0)) K_real
              (thetaLevel K_real (sched.L p) (canonWold K_real sched.L sched.d p (j0 + 1)) (j0 + 1))) := by
        intro p hp
        by_cases hpm : p = m + 1
        · subst hpm
          have hpl : prepLevels sched.d (m + 1) = sched.d (m + 1) + 1 := by
            unfold prepLevels; split_ifs <;> omega
          rcases hdef_m1 with hgood | hdef
          · left; intro j hj u hu; rw [hpl] at hj; simp only [posSets_new, ↓reduceIte] at hu
            exact hgood j hj u hu
          · exact Or.inr hdef
        · have hp' : p ∈ Icc 1 m := mem_Icc.2 ⟨(mem_Icc.1 hp).1, by have := (mem_Icc.1 hp).2; omega⟩
          rcases hdef_prev p hp' with hgood | hdef
          · left; intro j hj u hu; simp only [posSets_new, hpm, ↓reduceIte] at hu; exact hgood j hj u hu
          · exact Or.inr hdef
      have hrow_new_fn : ∀ (G' : ℕ → Finset ℕ) (hGeq : ∀ i ∈ Icc 1 (m + 1), originalMixtures G_prev i = originalMixtures G' i),
          ∀ h : ℕ, 96 ≤ 2 * h → ∀ tr ∈ (pt_next.congrSources hGeq).taggedRows h,
            tr.prep ∈ Icc 1 (m + 1) ∧ 1 ≤ tr.level ∧ tr.level ≤ prepLevels sched.d tr.prep ∧
            tr.data.rel = (n : ℝ) ^ (-1 / 5 : ℝ) ∧
            tr.data.err ≤ 2 * (n : ℝ) ^ (-12 : ℝ) ∧
            tr.data.eps ≤
              102400 * ((tr.level : ℝ) ^ 2 * K_real /
                (thetaLevel K_real (sched.L tr.prep) (canonWold K_real sched.L sched.d tr.prep tr.level) tr.level *
                  sched.L tr.prep * canonWold K_real sched.L sched.d tr.prep tr.level)) *
                (R_new tr.prep tr.level / K_real ^ 2) +
              386 * (1 / sched.L tr.prep ^ 2 + (n : ℝ) ^ (-1 / 10 : ℝ)) := by
        intro G' hGeq h hh tr htr
        rw [pt_next.congrSources_taggedRows hGeq h] at htr
        rcases hrow_m1 h hh tr htr with hpr | hcur
        · have hpr' : tr ∈ pt_prev.taggedRows h := by
            have hcast : ∀ {a b : ℕ}
                (hT : PreparationTrace (originalMixtures G_prev) sched.d b r_prev.out =
                  PreparationTrace (originalMixtures G_prev) sched.d a r_prev.out)
                (heq : b = a) (pt : PreparationTrace (originalMixtures G_prev) sched.d a r_prev.out),
                (hT.mpr pt).taggedRows h = pt.taggedRows h := by
              intro a b hT heq pt; subst heq; rfl
            rwa [hcast _ (Nat.add_sub_cancel m 1) pt_prev] at hpr
          have hr := hrow_prev h hh tr hpr'
          have hne : tr.prep ≠ m + 1 := by have := (mem_Icc.1 hr.1).2; omega
          refine ⟨mem_Icc.2 ⟨(mem_Icc.1 hr.1).1, by have := (mem_Icc.1 hr.1).2; omega⟩,
            hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, ?_⟩
          simpa [R_new, hne] using hr.2.2.2.2.2
        · have hpl : prepLevels sched.d (m + 1) = sched.d (m + 1) + 1 := by
            unfold prepLevels; split_ifs <;> omega
          refine ⟨by rw [hcur.1, mem_Icc]; omega, hcur.2.1, by rw [hcur.1, hpl]; exact hcur.2.2.1,
            hcur.2.2.2.1, hcur.2.2.2.2.1, ?_⟩
          simpa [R_new, hcur.1] using hcur.2.2.2.2.2
      -- Now split on whether m + 1 < sched.g (need G (m + 2) & H_new) or m + 1 = sched.g (done!)
      by_cases hmlt2 : m + 1 < sched.g
      · -- Case m + 1 < sched.g: collect ord_{m+2} from Block m + 2, merge with H_prev, hold out top D
        have hpm2 : m + 2 ∈ Icc 1 sched.g := mem_Icc.2 ⟨by omega, hmlt2⟩
        have hpos_end : sched.D ≤ (s_end.val.filter fun a => 0 < a).card := by
          have h1 : sched.D ≤ (s_prev.val.filter fun a => 0 < a).card := by
            have hD_le : sched.D ≤ (s_prev.val.filter fun a => M_prev ≤ a).card := hM_prev
            -- Actually every element in G_1 is > 0, or just use M_prev > 0? We can check s_prev has ≥ D pos pivots:
            have hcard_p : s_prev.val.card = len_prev + 2 := by simpa only [Nat.zero_add] using s_prev.property.reached.card valid (by omega : 0 + len_prev ≤ n)
            have hsp := Finset.card_filter_add_card_filter_not (s := s_prev.val) (fun a => 0 < a)
            have hz : (s_prev.val.filter fun a => ¬ 0 < a).card ≤ 1 :=
              Finset.card_le_one.2 fun a ha b hb => by rw [mem_filter] at ha hb; omega
            omega
          exact h1.trans (card_le_card (filter_subset_filter _ hs_prev_sub_end))
        obtain ⟨M_new, hMnew_pos, hMnew_few, hMnew_many⟩ := exists_dth_largest_pos s_end.val sched.D hD_pos hpos_end
        have hM_le_new : 2 ^ (sched.d (m + 1) + 1) * M_prev ≤ M_new := by
          apply dth_largest_ge_of_card hMnew_few
          rw [hs_end_eq]; exact hM_blk
        have hMprev_le_new : M_prev ≤ M_new :=
          (Nat.le_mul_of_pos_left M_prev (Nat.one_le_pow _ _ (by omega))).trans hM_le_new
        set ord_new := (availGates P K_real (sched.b_start (m + 2)) (sched.b_end (m + 2))).filter (fun u => act u = none)
        set pool_new := H_prev ∪ ord_new
        let idx_new := pool_new.filter (fun u => replayPivot valid s₀ act u ≤ M_new)
        let H_new := pool_new.filter (fun u => M_new < replayPivot valid s₀ act u)
        have hpool_split : idx_new ∪ H_new = pool_new := by
          ext u; simp only [idx_new, H_new, mem_union, mem_filter]; constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro h; rcases le_or_gt (replayPivot valid s₀ act u) M_new with hle | hgt
            · exact Or.inl ⟨h, hle⟩
            · exact Or.inr ⟨h, hgt⟩
        have hdisj_idx_H : Disjoint idx_new H_new := by
          rw [Finset.disjoint_left]; intro u h1 h2; rw [mem_filter] at h1 h2; omega
        have hpool_none : ∀ u ∈ pool_new, u < sched.b_end (m + 2) ∧ act u = none := by
          intro u hu
          rcases mem_union.1 hu with hH | ho
          · have hlt := hprev_ord_lt u (mem_union_right _ hH)
            refine ⟨by omega, ?_⟩
            dsimp only [act, appendAct]; simp only [hlt.1, ↓reduceIte]; exact hlt.2
          · rw [mem_filter] at ho
            have hmem := ho.1; unfold availGates at hmem; rw [mem_filter, mem_Ico] at hmem
            exact ⟨hmem.1.2, ho.2⟩
        have hinj_pool : Set.InjOn (replayPivot valid s₀ act) (pool_new : Set ℕ) := by
          intro u₁ hu₁ u₂ hu₂ heq
          have h1 := hpool_none u₁ (mem_coe.1 hu₁)
          have h2 := hpool_none u₂ (mem_coe.1 hu₂)
          exact replayPivot_inj valid s₀ act (by omega) (by omega) h1.2 h2.2 heq
        have hHnew_card : H_new.card < sched.D := by
          have himg : H_new.image (replayPivot valid s₀ act) ⊆ s_end.val.filter (fun a => M_new < a) := by
            intro z hz
            obtain ⟨u, hu, rfl⟩ := mem_image.1 hz
            rw [mem_filter] at hu ⊢
            have hn := hpool_none u hu.1
            exact ⟨replayPivot_mem_after valid s₀ act hn.1 (by omega) hn.2, hu.2⟩
          have hcard_eq : (H_new.image (replayPivot valid s₀ act)).card = H_new.card := Finset.card_image_of_injOn (hinj_pool.mono (Finset.coe_subset.2 (filter_subset _ _)))
          exact lt_of_le_of_lt (hcard_eq ▸ Finset.card_le_card himg) hMnew_few
        let G_new_set := idx_new.image (replayPivot valid s₀ act)
        have hGnew_card_eq : G_new_set.card = idx_new.card :=
          Finset.card_image_of_injOn (hinj_pool.mono (Finset.coe_subset.2 (filter_subset _ _)))
        -- Lower & upper bounds on ord_new.card and G_new_set.card
        have hord_new_lb : (sched.N_block (m + 2) : ℝ) - sched.L (m + 2) * K_real / 4 ≤ (ord_new.card : ℝ) := by
          have hcomp : availGates P K_real (sched.b_start (m + 2)) (sched.b_end (m + 2)) \ ord_new ⊆
              (Icc 1 (prepLevels sched.d (m + 1))).biUnion posSets_m1 := by
            intro u hu
            rw [mem_sdiff] at hu
            have hrg := hu.1; unfold availGates at hrg; rw [mem_filter, mem_Ico] at hrg
            have hsome : (act u).isSome = true := by
              cases hact : act u with
              | none => exact absurd (mem_filter.2 ⟨hu.1, hact⟩) hu.2
              | some _ => rfl
            have hbi := (hact_new_isSome u hrg.1.2).1 hsome
            obtain ⟨p, hp, hpu⟩ := mem_biUnion.1 hbi
            by_cases hpm : p = m + 1
            · subst hpm; simpa [posSets_new] using hpu
            · exfalso
              obtain ⟨j, hj, hju⟩ := mem_biUnion.1 hpu
              have hW := (hpos_new_spec p hp j hj).2 _ hju
              unfold availGates at hW; rw [mem_filter, mem_Ico] at hW
              have hwr := sched.hw_range p (mem_Icc.2 ⟨(mem_Icc.1 hp).1, by have := (mem_Icc.1 hp).2; omega⟩) (j - 1)
                (by have ⟨hj1, hj2⟩ := mem_Icc.1 hj; omega)
              have hbe := sched_b_end_le_b_start sched (p := p + 1) (q := m + 2)
                (by have := (mem_Icc.1 hp).1; omega) (by have := (mem_Icc.1 hp).2; omega) (by omega)
              omega
          have hsamp_card : ((Icc 1 (prepLevels sched.d (m + 1))).biUnion posSets_m1).card ≤
              ∑ j ∈ Icc 1 (prepLevels sched.d (m + 1)), poolSize K_real (sched.L (m + 1)) j := by
            refine (Finset.card_biUnion_le).trans ?_
            apply Finset.sum_le_sum; intro j hj
            have hpl : prepLevels sched.d (m + 1) = sched.d (m + 1) + 1 := by
              unfold prepLevels; split_ifs <;> omega
            rw [hpl] at hj; exact (hpos_m1 j hj).1.le
          have hsamp_r : ((((Icc 1 (prepLevels sched.d (m + 1))).biUnion posSets_m1).card : ℕ) : ℝ) ≤
              sched.L (m + 2) * K_real / 4 := by
            have h1 : ((((Icc 1 (prepLevels sched.d (m + 1))).biUnion posSets_m1).card : ℕ) : ℝ) ≤
                ∑ j ∈ Icc 1 (prepLevels sched.d (m + 1)), (poolSize K_real (sched.L (m + 1)) j : ℝ) := by
              exact_mod_cast hsamp_card
            exact h1.trans (block_sampling_le_quarter hn hs_pos sched (by omega) hmlt2)
          have hsdiff : (availGates P K_real (sched.b_start (m + 2)) (sched.b_end (m + 2)) \ ord_new).card + ord_new.card =
              sched.N_block (m + 2) := by
            rw [Finset.card_sdiff_add_card_eq_card (filter_subset _ _), sched.hb_card (m + 2) hpm2]
          have hle_c : (availGates P K_real (sched.b_start (m + 2)) (sched.b_end (m + 2)) \ ord_new).card ≤
              ((Icc 1 (prepLevels sched.d (m + 1))).biUnion posSets_m1).card := Finset.card_le_card hcomp
          have hle_r : ((availGates P K_real (sched.b_start (m + 2)) (sched.b_end (m + 2)) \ ord_new).card : ℝ) ≤
              sched.L (m + 2) * K_real / 4 := (Nat.cast_le.2 hle_c).trans hsamp_r
          have hsum_r : ((availGates P K_real (sched.b_start (m + 2)) (sched.b_end (m + 2)) \ ord_new).card : ℝ) +
              (ord_new.card : ℝ) = (sched.N_block (m + 2) : ℝ) := by exact_mod_cast hsdiff
          linarith only [hle_r, hsum_r]
        have hdisj_Hprev_ord : Disjoint H_prev ord_new := by
          rw [Finset.disjoint_left]; intro u h1 h2
          have hlt := (hprev_ord_lt u (mem_union_right _ h1)).1
          have hb := (mem_filter.1 h2).1; unfold availGates at hb; rw [mem_filter, mem_Ico] at hb
          omega
        have hGnew_lb : sched.L (m + 2) * K_real / 2 ≤ (G_new_set.card : ℝ) := by
          have hsum_c : idx_new.card + H_new.card = H_prev.card + ord_new.card := by
            rw [← Finset.card_union_of_disjoint hdisj_idx_H, hpool_split,
                Finset.card_union_of_disjoint hdisj_Hprev_ord]
          have hN_eq : (sched.N_block (m + 2) : ℝ) = sched.L (m + 2) * K_real := by
            rw [sched.hL_eq (m + 2) hpm2, div_mul_cancel₀ _ hK_pos.ne']
          have hD_q := sched_D_le_quarter_block hn hs_pos sched hpm2
          have hH_r : (H_new.card : ℝ) < (sched.D : ℝ) := by exact_mod_cast hHnew_card
          have hsum_r : (G_new_set.card : ℝ) + (H_new.card : ℝ) = (H_prev.card : ℝ) + (ord_new.card : ℝ) := by
            rw [hGnew_card_eq]; exact_mod_cast hsum_c
          have hHp_nn : (0 : ℝ) ≤ (H_prev.card : ℝ) := Nat.cast_nonneg _
          linarith only [hsum_r, hH_r, hD_q, hord_new_lb, hN_eq, hHp_nn]
        have hGnew_ub : (G_new_set.card : ℝ) ≤ 2 * sched.L (m + 2) * K_real := by
          have hle : idx_new.card ≤ H_prev.card + ord_new.card := by
            rw [← Finset.card_union_of_disjoint hdisj_Hprev_ord]; exact card_le_card (filter_subset _ _)
          have ho_le : ord_new.card ≤ sched.N_block (m + 2) := by
            rw [← sched.hb_card (m + 2) hpm2]; exact card_le_card (filter_subset _ _)
          have hN_eq : (sched.N_block (m + 2) : ℝ) = sched.L (m + 2) * K_real := by
            rw [sched.hL_eq (m + 2) hpm2, div_mul_cancel₀ _ hK_pos.ne']
          have hD_q := sched_D_le_quarter_block hn hs_pos sched hpm2
          have hHp_r : (H_prev.card : ℝ) < (sched.D : ℝ) := by exact_mod_cast hH_prev_card
          have hle_r : (G_new_set.card : ℝ) ≤ (H_prev.card : ℝ) + (sched.N_block (m + 2) : ℝ) := by
            rw [hGnew_card_eq]
            have : idx_new.card ≤ H_prev.card + sched.N_block (m + 2) := hle.trans (Nat.add_le_add_left ho_le _)
            exact_mod_cast this
          linarith only [hle_r, hHp_r, hD_q, hN_eq]
        have hGnew_pos : 0 < G_new_set.card := by
          have hL_pos := sched_L_pos sched hs_pos (m + 2) hpm2
          have : (0 : ℝ) < (G_new_set.card : ℝ) := lt_of_lt_of_le (by positivity) hGnew_lb
          exact_mod_cast this
        let G_fn : ℕ → Finset ℕ := fun p => if p = m + 2 then G_new_set else G_prev p
        let idx_fn : ℕ → Finset ℕ := fun p => if p = m + 2 then idx_new else idx_prev p
        have hGeq_m1 : ∀ i ∈ Icc 1 (m + 1), originalMixtures G_prev i = originalMixtures G_fn i := by
          intro i hi
          have hne : i ≠ m + 2 := by have := (mem_Icc.1 hi).2; omega
          have h1ne : (1 : ℕ) ≠ m + 2 := by omega
          simp [originalMixtures, G_fn, hne]
        let pt_new := pt_next.congrSources hGeq_m1
        have hdisj_prev_new : ∀ p ∈ Icc 1 (m + 1), Disjoint (idx_prev p) idx_new := by
          intro p hp
          rw [Finset.disjoint_left]; intro u h1 h2
          rcases mem_union.1 (mem_filter.1 h2).1 with hH | ho
          · exact Finset.disjoint_left.1 (hdisj_H_prev p hp) h1 hH
          · have hlt := (hprev_ord_lt u (mem_union_left _ (mem_biUnion.2 ⟨p, hp, h1⟩))).1
            have hb := (mem_filter.1 ho).1; unfold availGates at hb; rw [mem_filter, mem_Ico] at hb
            omega
        have hdisj_prev_Hnew : ∀ p ∈ Icc 1 (m + 1), Disjoint (idx_prev p) H_new := by
          intro p hp
          rw [Finset.disjoint_left]; intro u h1 h2
          rcases mem_union.1 (mem_filter.1 h2).1 with hH | ho
          · exact Finset.disjoint_left.1 (hdisj_H_prev p hp) h1 hH
          · have hlt := (hprev_ord_lt u (mem_union_left _ (mem_biUnion.2 ⟨p, hp, h1⟩))).1
            have hb := (mem_filter.1 ho).1; unfold availGates at hb; rw [mem_filter, mem_Ico] at hb
            omega
        have hGnew_card_sum : G_new_set.card + (G_prev 1).card ≤ n := by
          have hsub : idx_prev 1 ∪ idx_new ⊆ availGates P K_real sched.D p_cut := by
            intro u hu
            rcases mem_union.1 hu with h1 | h2
            · have hmem : u ∈ (Icc 1 (m + 1)).biUnion idx_prev ∪ H_prev :=
                mem_union_left _ (mem_biUnion.2 ⟨1, mem_Icc.2 ⟨le_rfl, by omega⟩, h1⟩)
              rw [hunion_prev, mem_filter] at hmem
              obtain ⟨q, hq, hqu⟩ := mem_biUnion.1 hmem.1
              have hrg := sched.hb_range q (mem_Icc.2 ⟨(mem_Icc.1 hq).1, by have := (mem_Icc.1 hq).2; omega⟩)
              unfold availGates at hqu ⊢; rw [mem_filter, mem_Ico] at hqu ⊢
              exact ⟨⟨by omega, by omega⟩, hqu.2⟩
            · rcases mem_union.1 (mem_filter.1 h2).1 with hH | ho
              · have hmem : u ∈ (Icc 1 (m + 1)).biUnion idx_prev ∪ H_prev := mem_union_right _ hH
                rw [hunion_prev, mem_filter] at hmem
                obtain ⟨q, hq, hqu⟩ := mem_biUnion.1 hmem.1
                have hrg := sched.hb_range q (mem_Icc.2 ⟨(mem_Icc.1 hq).1, by have := (mem_Icc.1 hq).2; omega⟩)
                unfold availGates at hqu ⊢; rw [mem_filter, mem_Ico] at hqu ⊢
                exact ⟨⟨by omega, by omega⟩, hqu.2⟩
              · have hqu := (mem_filter.1 ho).1
                unfold availGates at hqu ⊢; rw [mem_filter, mem_Ico] at hqu ⊢
                exact ⟨⟨by omega, by omega⟩, hqu.2⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint (hdisj_prev_new 1 (mem_Icc.2 ⟨le_rfl, by omega⟩))] at hle
          have hav_le : (availGates P K_real sched.D p_cut).card ≤ n := by
            unfold availGates
            exact (card_filter_le _ _).trans (by rw [Nat.card_Ico]; omega)
          have hG1c := (hG_prev_spec 1 (mem_Icc.2 ⟨le_rfl, by omega⟩)).2.1
          omega
        refine ⟨act, G_fn, idx_fn, H_new, M_new, M_law_next, r_next, pt_new, posSets_new, R_new,
          hpos_new_spec, hact_new_isSome, ?_, ?_, ?_, hHnew_card, ?_, ?_, ?_, hMnew_many,
          by simpa [show m ≠ 0 by omega] using hr_next_card, ?_,
          hpack_next, by simpa [show m ≠ 0 by omega] using hsmall_next,
          by simpa [show m ≠ 0 by omega] using hatom_next,
          by simpa [show m ≠ 0 by omega] using hself_next,
          hR_new_nn, hR_new_tot, hdef_new, hrow_new_fn G_fn hGeq_m1⟩
        · intro p hp q hq hne
          rw [mem_coe, mem_Icc] at hp hq; simp only [hmlt2, ↓reduceIte] at hp hq
          dsimp only [Function.onFun]
          by_cases hpm : p = m + 2
          · subst hpm
            have hqm : q ≠ m + 2 := hne.symm
            simp only [idx_fn, ↓reduceIte, hqm]
            exact (hdisj_prev_new q (mem_Icc.2 ⟨hq.1, by omega⟩)).symm
          · by_cases hqm : q = m + 2
            · subst hqm
              simp only [idx_fn, ↓reduceIte, hpm]
              exact hdisj_prev_new p (mem_Icc.2 ⟨hp.1, by omega⟩)
            · simp only [idx_fn, hpm, hqm, ↓reduceIte]
              exact hdisj_idx_prev (mem_Icc.2 ⟨hp.1, by omega⟩) (mem_Icc.2 ⟨hq.1, by omega⟩) hne
        · intro p hp
          simp only [hmlt2, ↓reduceIte, mem_Icc] at hp
          by_cases hpm : p = m + 2
          · subst hpm; simpa [idx_fn] using hdisj_idx_H
          · simp only [idx_fn, hpm, ↓reduceIte]
            exact hdisj_prev_Hnew p (mem_Icc.2 ⟨hp.1, by omega⟩)
        · simp only [hmlt2, ↓reduceIte]
          rw [show Icc 1 (m + 2) = insert (m + 2) (Icc 1 (m + 1)) by ext x; simp; omega, biUnion_insert]
          have hbi_eq : (Icc 1 (m + 1)).biUnion idx_fn = (Icc 1 (m + 1)).biUnion idx_prev := by
            apply biUnion_congr rfl; intro p hp
            have hne : p ≠ m + 2 := by have := (mem_Icc.1 hp).2; omega
            simp [idx_fn, hne]
          rw [hbi_eq]; simp only [idx_fn, ↓reduceIte]
          have hrearr : (idx_new ∪ (Icc 1 (m + 1)).biUnion idx_prev) ∪ H_new =
              ((Icc 1 (m + 1)).biUnion idx_prev ∪ H_prev) ∪ ord_new := by
            calc (idx_new ∪ (Icc 1 (m + 1)).biUnion idx_prev) ∪ H_new
              _ = (Icc 1 (m + 1)).biUnion idx_prev ∪ (idx_new ∪ H_new) := by
                  rw [Finset.union_comm idx_new, Finset.union_assoc]
              _ = (Icc 1 (m + 1)).biUnion idx_prev ∪ (H_prev ∪ ord_new) := by rw [hpool_split]
              _ = ((Icc 1 (m + 1)).biUnion idx_prev ∪ H_prev) ∪ ord_new := by rw [← Finset.union_assoc]
          rw [hrearr, hunion_prev]
          ext u; simp only [mem_union, mem_filter, mem_biUnion, mem_insert, ord_new]
          constructor
          · rintro (⟨⟨p, hp, hpu⟩, hact_p⟩ | ⟨hmem2, hact2⟩)
            · have hlt : u < len_prev := by
                unfold availGates at hpu; rw [mem_filter, mem_Ico] at hpu
                by_cases heq : p = m + 1
                · subst heq; exact hpu.1.2
                · have hle := sched_b_end_le_b_start sched (p := p) (q := m + 1)
                    (mem_Icc.1 hp).1 (by have := (mem_Icc.1 hp).2; omega) (by omega)
                  have := hbm1_rg.2.1; omega
              refine ⟨⟨p, Or.inr hp, hpu⟩, ?_⟩
              dsimp only [act, appendAct]; simp only [hlt, ↓reduceIte]; exact hact_p
            · exact ⟨⟨m + 2, Or.inl rfl, hmem2⟩, hact2⟩
          · rintro ⟨⟨p, rfl | hp, hpu⟩, hnone⟩
            · exact Or.inr ⟨hpu, hnone⟩
            · have hlt : u < len_prev := by
                unfold availGates at hpu; rw [mem_filter, mem_Ico] at hpu
                by_cases heq : p = m + 1
                · subst heq; exact hpu.1.2
                · have hle := sched_b_end_le_b_start sched (p := p) (q := m + 1)
                    (mem_Icc.1 hp).1 (by have := (mem_Icc.1 hp).2; omega) (by omega)
                  have := hbm1_rg.2.1; omega
              refine Or.inl ⟨⟨p, hp, hpu⟩, ?_⟩
              dsimp only [act, appendAct] at hnone; simpa only [hlt, ↓reduceIte] using hnone
        · intro p hp
          simp only [hmlt2, ↓reduceIte, mem_Icc] at hp
          by_cases hpm : p = m + 2
          · subst hpm; simp only [G_fn, idx_fn, ↓reduceIte]
            refine ⟨rfl, hGnew_card_eq, hGnew_lb, hGnew_ub, hGnew_pos, ?_, ?_⟩
            · intro z hz
              obtain ⟨u, hu, rfl⟩ := mem_image.1 hz
              have hn := hpool_none u (mem_filter.1 hu).1
              exact replayPivot_mem_after valid s₀ act hn.1 (by omega) hn.2
            · intro z hz
              obtain ⟨u, hu, rfl⟩ := mem_image.1 hz
              rw [mem_filter] at hu
              refine ⟨?_, hu.2⟩
              rcases mem_union.1 hu.1 with hH | ho
              · have hmem : u ∈ (Icc 1 (m + 1)).biUnion idx_prev ∪ H_prev := mem_union_right _ hH
                rw [hunion_prev, mem_filter] at hmem
                obtain ⟨q, hq, hqu⟩ := mem_biUnion.1 hmem.1
                have hrg := sched.hb_range q (mem_Icc.2 ⟨(mem_Icc.1 hq).1, by have := (mem_Icc.1 hq).2; omega⟩)
                have hloss := havail_loss_lt_D u (sched.b_start q) (sched.b_end q) hrg.1 hrg.2.2 hqu
                unfold availGates at hqu; rw [mem_filter, mem_Ico] at hqu
                have hlt : 0 + u < n := by omega
                have hpos := ord_gate_pos_of_avail (D := sched.D) valid (replayPrefix valid s₀ act u (by omega)) hlt (by omega) (by simpa only [Nat.zero_add] using hloss)
                simp only [replayPivot, hlt, ↓reduceDIte]; exact hpos.2.2
              · have hqu := (mem_filter.1 ho).1
                have hloss := havail_loss_lt_D u (sched.b_start (m + 2)) (sched.b_end (m + 2)) hbm2_rg.1 hbm2_rg.2.2 hqu
                unfold availGates at hqu; rw [mem_filter, mem_Ico] at hqu
                have hlt : 0 + u < n := by omega
                have hpos := ord_gate_pos_of_avail (D := sched.D) valid (replayPrefix valid s₀ act u (by omega)) hlt (by omega) (by simpa only [Nat.zero_add] using hloss)
                simp only [replayPivot, hlt, ↓reduceDIte]; exact hpos.2.2
          · simp only [G_fn, idx_fn, hpm, ↓reduceIte]
            have hp' : p ∈ Icc 1 (m + 1) := mem_Icc.2 ⟨hp.1, by omega⟩
            have hsp := hG_prev_spec p hp'
            refine ⟨hG_prev_piv p hp', hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2.1,
              hsp.2.2.2.2.2.1.trans hs_prev_sub_end,
              fun z hz => ⟨(hsp.2.2.2.2.2.2 z hz).1, (hsp.2.2.2.2.2.2 z hz).2.trans hMprev_le_new⟩⟩
        · intro p hp q hq hne
          rw [mem_coe, mem_Icc] at hp hq; simp only [hmlt2, ↓reduceIte] at hp hq
          dsimp only [Function.onFun]
          have hdisj_G_new : ∀ r ∈ Icc 1 (m + 1), Disjoint (G_prev r) G_new_set := by
            intro r hr
            rw [hG_prev_piv r hr, Finset.disjoint_left]
            intro z hz1 hz2
            obtain ⟨u₁, hu₁, rfl⟩ := mem_image.1 hz1
            obtain ⟨u₂, hu₂, heq⟩ := mem_image.1 hz2
            have hn1 := hprev_ord_lt u₁ (mem_union_left _ (mem_biUnion.2 ⟨r, hr, hu₁⟩))
            have hact1 : act u₁ = none := by dsimp only [act, appendAct]; simp only [hn1.1, ↓reduceIte]; exact hn1.2
            have hn2 := hpool_none u₂ (mem_filter.1 hu₂).1
            have hEq := replayPivot_inj valid s₀ act (by omega) (by omega) hn2.2 hact1 heq
            subst hEq
            exact Finset.disjoint_left.1 (hdisj_prev_new r hr) hu₁ hu₂
          by_cases hpm : p = m + 2
          · subst hpm
            have hqm : q ≠ m + 2 := hne.symm
            simp only [G_fn, ↓reduceIte, hqm]
            exact (hdisj_G_new q (mem_Icc.2 ⟨hq.1, by omega⟩)).symm
          · by_cases hqm : q = m + 2
            · subst hqm
              simp only [G_fn, ↓reduceIte, hpm]
              exact hdisj_G_new p (mem_Icc.2 ⟨hp.1, by omega⟩)
            · simp only [G_fn, hpm, hqm, ↓reduceIte]
              exact hdisj_G_prev (mem_Icc.2 ⟨hp.1, by omega⟩) (mem_Icc.2 ⟨hq.1, by omega⟩) hne
        · intro p hp
          simp only [hmlt2, ↓reduceIte, mem_Icc] at hp
          by_cases hpm : p = m + 2
          · subst hpm; simpa [G_fn, show (1 : ℕ) ≠ m + 2 by omega] using hGnew_card_sum
          · simp only [G_fn, hpm, show (1 : ℕ) ≠ m + 2 by omega, ↓reduceIte]
            exact hG_card_prev p (mem_Icc.2 ⟨hp.1, by omega⟩)
        · obtain ⟨x_out, hxa, hxb⟩ := hx_next
          exact ⟨x_out, hxa, fun a => ⟨by rw [hs_end_eq]; exact (hxb a).1, (hxb a).2.1, (hxb a).2.2.trans hM_le_new⟩⟩
      · -- Case ¬ (m + 1 < sched.g) (so m + 1 = sched.g, m_blk = m + 1, done!)
        have hMprev_le_pow : M_prev ≤ 2 ^ (sched.d (m + 1) + 1) * M_prev :=
          Nat.le_mul_of_pos_left M_prev (Nat.one_le_pow _ _ (by omega))
        refine ⟨act, G_prev, idx_prev, H_prev, 2 ^ (sched.d (m + 1) + 1) * M_prev, M_law_next, r_next,
          pt_next, posSets_new, R_new,
          hpos_new_spec, hact_new_isSome,
          by simpa [hmlt2] using hdisj_idx_prev,
          by simpa [hmlt2] using hdisj_H_prev,
          ?_, hH_prev_card, ?_,
          by simpa [hmlt2] using hdisj_G_prev,
          by simpa [hmlt2] using hG_card_prev,
          by rw [hs_end_eq]; exact hM_blk,
          by simpa [show m ≠ 0 by omega] using hr_next_card, ?_,
          hpack_next, by simpa [show m ≠ 0 by omega] using hsmall_next,
          by simpa [show m ≠ 0 by omega] using hatom_next,
          by simpa [show m ≠ 0 by omega] using hself_next,
          hR_new_nn, hR_new_tot, hdef_new,
          by simpa [PreparationTrace.congrSources_taggedRows] using hrow_new_fn G_prev (fun _ _ => rfl)⟩
        · simp only [hmlt2, ↓reduceIte]
          rw [hunion_prev]
          ext u; simp only [mem_filter]
          constructor
          · rintro ⟨hu, hnone⟩
            have hlt : u < len_prev := by
              obtain ⟨p, hp, hpu⟩ := mem_biUnion.1 hu
              unfold availGates at hpu; rw [mem_filter, mem_Ico] at hpu
              by_cases heq : p = m + 1
              · subst heq; exact hpu.1.2
              · have hle := sched_b_end_le_b_start sched (p := p) (q := m + 1)
                  (mem_Icc.1 hp).1 (by have := (mem_Icc.1 hp).2; omega) (by omega)
                have := hbm1_rg.2.1; omega
            exact ⟨hu, by dsimp only [act, appendAct]; simp only [hlt, ↓reduceIte]; exact hnone⟩
          · rintro ⟨hu, hnone⟩
            have hlt : u < len_prev := by
              obtain ⟨p, hp, hpu⟩ := mem_biUnion.1 hu
              unfold availGates at hpu; rw [mem_filter, mem_Ico] at hpu
              by_cases heq : p = m + 1
              · subst heq; exact hpu.1.2
              · have hle := sched_b_end_le_b_start sched (p := p) (q := m + 1)
                  (mem_Icc.1 hp).1 (by have := (mem_Icc.1 hp).2; omega) (by omega)
                have := hbm1_rg.2.1; omega
            dsimp only [act, appendAct] at hnone; simp only [hlt, ↓reduceIte] at hnone
            exact ⟨hu, hnone⟩
        · intro p hp
          simp only [hmlt2, ↓reduceIte] at hp
          have hsp := hG_prev_spec p hp
          refine ⟨hG_prev_piv p hp, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2.1,
            hsp.2.2.2.2.2.1.trans hs_prev_sub_end,
            fun z hz => ⟨(hsp.2.2.2.2.2.2 z hz).1, (hsp.2.2.2.2.2.2 z hz).2.trans hMprev_le_pow⟩⟩
        · obtain ⟨x_out, hxa, hxb⟩ := hx_next
          exact ⟨x_out, hxa, fun a => ⟨by rw [hs_end_eq]; exact (hxb a).1, (hxb a).2.1, (hxb a).2.2⟩⟩

end
end MultiplicationBudget.RollingFourier

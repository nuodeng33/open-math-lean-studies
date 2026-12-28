module
public import RollingFourier.AdaptiveStepFull
public import RollingFourier.SequentialExist
public import RollingFourier.SamplingCharge
public import RollingFourier.WindowRatio

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset CutRanks Variations Specialization ProjectiveSections LocalFlags
noncomputable section

/-- Pure route-gate window data for one level of the rolling-pools construction:
only the monotone gate index schedule, candidate count `N`, cutoff `cut`, and warm-up block length `warm`.
Contains ZERO internal probability parameters, ZERO `ProbOk`, and ZERO external bounds. -/
structure GateWindow {K : Type} [Field K] [CharZero K] (P : Route K) (n : ℕ) where
  gate : ℕ → ℕ
  hg : StrictMono gate
  N : ℕ
  cut : ℕ
  warm : ℕ
  hgate : ∀ i < N, gate i < cut
  hN : 0 < N

/-- Concatenate two sequential route action schedules across `cut₁` and `cut₂`. -/
def appendAct (cut₁ : ℕ) (act₁ act₂ : ℕ → Option (ℕ × ℕ)) (k : ℕ) : Option (ℕ × ℕ) :=
  if k < cut₁ then act₁ k else act₂ (k - cut₁)

lemma replayPrefix_congr_len {K : Type} [Field K] [CharZero K]
    {P : Route K} {n bound pos : ℕ} (valid : P.Valid bound n) (s : Reach P pos)
    (act : ℕ → Option (ℕ × ℕ)) {c₁ c₂ : ℕ} (hc : c₁ = c₂)
    (h1 : pos + c₁ ≤ n) (h2 : pos + c₂ ≤ n) :
    (replayPrefix valid s act c₁ h1).val = (replayPrefix valid s act c₂ h2).val := by
  subst hc; rfl

/-- Casting a `Reach` state along `a = b` and applying `replayStep` preserves equality up to cast. -/
lemma replayStep_cast {K : Type} [Field K] [CharZero K]
    {P : Route K} {n bound a b : ℕ} (valid : P.Valid bound n)
    (hab : a = b) (ha : a < n) (hb : b < n)
    (s : Reach P a) (t : Reach P b) (hval : s.val = t.val) (action : Option (ℕ × ℕ)) :
    (replayStep valid ha s action).val = (replayStep valid hb t action).val := by
  subst hab
  have hst : s = t := Subtype.ext hval
  subst hst
  rfl

/-- Sequential composition of `replayPrefix`: running `act₁` for `cut₁` steps and then `act₂` for `cut₂`
steps produces the exact same `Reach` state (up to `pos + (cut₁ + cut₂) = (pos + cut₁) + cut₂`) as
running `appendAct cut₁ act₁ act₂` for `cut₁ + cut₂` steps. -/
lemma replayPrefix_append_val {K : Type} [Field K] [CharZero K]
    {P : Route K} {n bound pos : ℕ} (valid : P.Valid bound n) (s₀ : Reach P pos)
    (act₁ act₂ : ℕ → Option (ℕ × ℕ)) (cut₁ cut₂ : ℕ)
    (h1 : pos + cut₁ ≤ n) (h2 : (pos + cut₁) + cut₂ ≤ n) (h12 : pos + (cut₁ + cut₂) ≤ n) :
    (replayPrefix valid (replayPrefix valid s₀ act₁ cut₁ h1) act₂ cut₂ h2).val =
      (replayPrefix valid s₀ (appendAct cut₁ act₁ act₂) (cut₁ + cut₂) h12).val := by
  induction cut₂ with
  | zero =>
    simp only [replayPrefix, Nat.add_zero]
    have hdep := replayPrefix_depends valid s₀ act₁ (appendAct cut₁ act₁ act₂) cut₁ h1
      (fun j hj => by simp [appendAct, hj])
    exact congrArg Subtype.val hdep
  | succ k ih =>
    have hlen_eq : cut₁ + (k + 1) = (cut₁ + k) + 1 := by omega
    rw [replayPrefix_congr_len valid s₀ (appendAct cut₁ act₁ act₂) hlen_eq h12 (by omega)]
    simp only [replayPrefix]
    have hact_eq : appendAct cut₁ act₁ act₂ (cut₁ + k) = act₂ k := by
      unfold appendAct
      have hnot : ¬ (cut₁ + k < cut₁) := by omega
      simp [hnot]
    rw [hact_eq]
    exact replayStep_cast valid (by omega) (by omega) (by omega) _ _
      (ih (by omega) (by omega)) (act₂ k)

/-- `routeOrdinaryLoss` on `appendAct cut₁ act₁ act₂` agrees with `act₁` on `[0, cut₁)` and
with `act₂` starting from `s₁` (`s₁.val = (replayPrefix valid s₀ act₁ cut₁ h1).val`) on `[cut₁, cut₁ + cut₂)`. -/
lemma routeOrdinaryLoss_append_split {K : Type} [Field K] [CharZero K]
    {P : Route K} {n bound pos pos₁ : ℕ} (valid : P.Valid bound n)
    (s₀ : Reach P pos) (s₁ : Reach P pos₁)
    (act₁ act₂ : ℕ → Option (ℕ × ℕ)) (cut₁ cut₂ : ℕ)
    (hpos₁ : pos₁ = pos + cut₁)
    (h1 : pos + cut₁ ≤ n) (h12 : pos + (cut₁ + cut₂) ≤ n)
    (hs₁_val : s₁.val = (replayPrefix valid s₀ act₁ cut₁ h1).val) :
    (∑ k ∈ (range cut₁).filter (fun k => act₁ k = none), routeOrdinaryLoss valid s₀ act₁ k) +
    (∑ k ∈ (range cut₂).filter (fun k => act₂ k = none), routeOrdinaryLoss valid s₁ act₂ k) =
    ∑ k ∈ (range (cut₁ + cut₂)).filter (fun k => appendAct cut₁ act₁ act₂ k = none),
      routeOrdinaryLoss valid s₀ (appendAct cut₁ act₁ act₂) k := by
  subst hpos₁
  have hst₁ : s₁ = replayPrefix valid s₀ act₁ cut₁ h1 := Subtype.ext hs₁_val
  subst hst₁
  -- Split range (cut₁ + cut₂) into range cut₁ and (range cut₂).map (addLeftEmbedding cut₁)
  have hdisj : Disjoint ((range cut₁).filter (fun k => appendAct cut₁ act₁ act₂ k = none))
      (((range cut₂).filter (fun k => act₂ k = none)).image (fun k => cut₁ + k)) := by
    rw [disjoint_left]
    intro x hx1 hx2
    have hlt : x < cut₁ := mem_range.1 (mem_filter.1 hx1).1
    obtain ⟨k, _, rfl⟩ := mem_image.1 hx2
    omega
  have hunion : (range (cut₁ + cut₂)).filter (fun k => appendAct cut₁ act₁ act₂ k = none) =
      ((range cut₁).filter (fun k => appendAct cut₁ act₁ act₂ k = none)) ∪
      (((range cut₂).filter (fun k => act₂ k = none)).image (fun k => cut₁ + k)) := by
    ext x
    simp only [mem_filter, mem_range, mem_union, mem_image]
    unfold appendAct
    by_cases hlt : x < cut₁
    · rw [ite_eq_left hlt]
      constructor
      · intro ⟨_, hnone⟩; exact Or.inl ⟨hlt, hnone⟩
      · rintro (⟨_, hnone⟩ | ⟨k, _, rfl⟩)
        · exact ⟨by omega, hnone⟩
        · omega
    · rw [ite_eq_right hlt]
      constructor
      · intro ⟨h12_lt, hnone⟩
        exact Or.inr ⟨x - cut₁, ⟨by omega, hnone⟩, by omega⟩
      · rintro (⟨hlt', _⟩ | ⟨k, ⟨hk, hnone⟩, rfl⟩)
        · exact absurd hlt' hlt
        · simpa [show cut₁ + k - cut₁ = k by omega] using And.intro (by omega) hnone
  rw [hunion, sum_union hdisj]
  congr 1
  · have hfilt : (range cut₁).filter (fun k => appendAct cut₁ act₁ act₂ k = none) =
        (range cut₁).filter (fun k => act₁ k = none) := by
      apply filter_congr
      intro k hk
      simp [appendAct, mem_range.1 hk]
    rw [hfilt]
    apply sum_congr rfl
    intro k hk
    have hlt : k < cut₁ := mem_range.1 (mem_filter.1 hk).1
    unfold routeOrdinaryLoss
    split_ifs with H
    · have hdep := replayPrefix_depends valid s₀ act₁ (appendAct cut₁ act₁ act₂) k H.le
        (fun j hj => by simp [appendAct, show j < cut₁ by omega])
      have hfn : ∀ (qa qb : Reach P (pos + k)), qa = qb →
          ((P.loss ⊤ (pos + k) - charge qa.val (choose_gate_plan valid H qa.property).a
            (choose_gate_plan valid H qa.property).b (choose_gate_plan valid H qa.property).z : ℕ) : ℝ) =
          ((P.loss ⊤ (pos + k) - charge qb.val (choose_gate_plan valid H qb.property).a
            (choose_gate_plan valid H qb.property).b (choose_gate_plan valid H qb.property).z : ℕ) : ℝ) := by
        intro qa qb hq; subst hq; rfl
      exact hfn _ _ hdep
    · rfl
  · rw [sum_image (fun a _ b _ hab => Nat.add_left_cancel hab)]
    apply sum_congr rfl
    intro k hk
    have hk_lt : k < cut₂ := mem_range.1 (mem_filter.1 hk).1
    have H1 : (pos + cut₁) + k < n := by omega
    have H2 : pos + (cut₁ + k) < n := by omega
    unfold routeOrdinaryLoss
    simp only [H1, H2, ↓reduceDIte]
    have happ := replayPrefix_append_val valid s₀ act₁ act₂ cut₁ k h1 H1.le H2.le
    have hpos_eq : (pos + cut₁) + k = pos + (cut₁ + k) := by omega
    -- Generalize the two Reach states across hpos_eq
    have hgen : ∀ (a b : ℕ) (hab : a = b) (ha : a < n) (hb : b < n) (qa : Reach P a) (qb : Reach P b),
        qa.val = qb.val →
        ((P.loss ⊤ a - charge qa.val (choose_gate_plan valid ha qa.property).a
          (choose_gate_plan valid ha qa.property).b (choose_gate_plan valid ha qa.property).z : ℕ) : ℝ) =
        ((P.loss ⊤ b - charge qb.val (choose_gate_plan valid hb qb.property).a
          (choose_gate_plan valid hb qb.property).b (choose_gate_plan valid hb qb.property).z : ℕ) : ℝ) := by
      intro a b hab ha hb qa qb hqval
      subst hab
      have hq : qa = qb := Subtype.ext hqval
      subst hq
      rfl
    exact hgen ((pos + cut₁) + k) (pos + (cut₁ + k)) hpos_eq H1 H2 _ _ happ

/-- Explicit action-schedule version of `actual_warmup_blocks`: running `(fun _ => none)` for `k * step`
steps doubles the `D`-th largest pivot threshold `k` times. -/
theorem actual_warmup_blocks_replay {K : Type} [Field K] [CharZero K]
    {P : Route K} {n bound pos : ℕ} (valid : P.Valid bound n)
    (s : Reach P pos) (D M k step : ℕ) (hbound : pos + k * step ≤ n)
    (havail : ∀ j < k, ∃ G : Finset ℕ,
      (∀ i < step, i ∈ G → P.loss ⊤ (pos + j * step + i) < D) ∧
      D ≤ ((range step).filter fun i => i ∈ G).card)
    (hstart : D ≤ (s.val.filter fun a => M ≤ a).card) :
    let s' := replayPrefix valid s (fun _ => none) (k * step) hbound
    s.val ⊆ s'.val ∧
    D ≤ (s'.val.filter fun a => 2 ^ k * M ≤ a).card := by
  refine ⟨replayPrefix_subset valid s (fun _ => none) (k * step) hbound, ?_⟩
  induction k with
  | zero =>
    change D ≤ ((replayPrefix valid s (fun _ => none) (0 * step) hbound).val.filter fun a => 2 ^ 0 * M ≤ a).card
    have hval : (replayPrefix valid s (fun _ => none) (0 * step) hbound).val = s.val :=
      replayPrefix_congr_len valid s (fun _ => none) (Nat.zero_mul step) hbound (by omega)
    rw [hval]; simpa using hstart
  | succ k ih =>
    have hprev_bound : pos + k * step ≤ n := by nlinarith
    have hM_k := ih hprev_bound (fun j hj => havail j (by omega))
    obtain ⟨G, hG_loss, hG_card⟩ := havail k (Nat.lt_succ_self k)
    let s_k := replayPrefix valid s (fun _ => none) (k * step) hprev_bound
    have hstep_bound : (pos + k * step) + step ≤ n := by
      have : pos + (k + 1) * step = (pos + k * step) + step := by ring
      omega
    have hnext := actual_sparse_warmup valid s_k (fun _ => none) step D (2 ^ k * M) hstep_bound G
      hG_loss (fun _ _ _ => rfl) hM_k hG_card
    have h12 : pos + (k * step + step) ≤ n := by
      have : k * step + step = (k + 1) * step := by ring
      omega
    have happ := replayPrefix_append_val valid s (fun _ => none) (fun _ => none) (k * step) step
      hprev_bound hstep_bound h12
    have hdep := replayPrefix_depends valid s (appendAct (k * step) (fun _ => none) (fun _ => none))
      (fun _ => none) (k * step + step) h12 (fun j _ => by unfold appendAct; split_ifs <;> rfl)
    have hmul_eq : k * step + step = (k + 1) * step := by ring
    have hval_eq : (replayPrefix valid s_k (fun _ => none) step hstep_bound).val =
        (replayPrefix valid s (fun _ => none) ((k + 1) * step) hbound).val := by
      rw [happ, congrArg Subtype.val hdep]
      exact replayPrefix_congr_len valid s (fun _ => none) hmul_eq h12 hbound
    rw [← hval_eq]
    have h2 : 2 * (2 ^ k * M) = 2 ^ (k + 1) * M := by rw [pow_succ]; ring
    simpa [h2] using hnext

/-- Canonical multiplicity cap `b_mult(M_pref) = max 10 ⌈log₂(10 * M_pref + 1)⌉₊`. -/
def canonBMult (M_pref : ℕ) : ℕ :=
  max 10 ⌈Real.log (10 * (M_pref : ℝ) + 1) / Real.log 2⌉₊

lemma canonBMult_ge_ten (M_pref : ℕ) : 10 ≤ canonBMult M_pref := le_max_left _ _

lemma canonBMult_pos (M_pref : ℕ) : 0 < canonBMult M_pref :=
  lt_of_lt_of_le (by norm_num) (canonBMult_ge_ten M_pref)

lemma canonBMult_log (M_pref : ℕ) :
    Real.log (10 * (M_pref : ℝ) + 1) / Real.log 2 ≤ (canonBMult M_pref : ℝ) := by
  have h1 : Real.log (10 * (M_pref : ℝ) + 1) / Real.log 2 ≤
      (⌈Real.log (10 * (M_pref : ℝ) + 1) / Real.log 2⌉₊ : ℝ) := Nat.le_ceil _
  exact h1.trans (Nat.cast_le.2 (le_max_right _ _))

/-- Canonical occupancy threshold `b₀(K, L) = max 1 ⌈K / L^2⌉₊` (matching `ROLLING-POOLS.md` §4 `b = ⌈K / L^2⌉`). -/
def canonB0 (K_real L : ℝ) : ℕ :=
  max 1 ⌈K_real / L ^ 2⌉₊

lemma canonB0_ge_one (K_real L : ℝ) : 1 ≤ canonB0 K_real L := le_max_left _ _

lemma canonB0_ge (K_real L : ℝ) : K_real / L ^ 2 ≤ (canonB0 K_real L : ℝ) :=
  (Nat.le_ceil (K_real / L ^ 2)).trans (Nat.cast_le.2 (le_max_right _ _))

lemma canonB0_le (K_real L : ℝ) (hK : 0 ≤ K_real) (_hL : 0 < L) :
    (canonB0 K_real L : ℝ) ≤ K_real / L ^ 2 + 1 := by
  unfold canonB0
  have hdiv_nn : 0 ≤ K_real / L ^ 2 := div_nonneg hK (sq_nonneg L)
  by_cases h1 : ⌈K_real / L ^ 2⌉₊ ≤ 1
  · rw [max_eq_left h1]
    push_cast; linarith
  · rw [max_eq_right (by omega)]
    exact (Nat.ceil_lt_add_one hdiv_nn).le

lemma canonB0_antitone (K_real L₁ L₂ : ℝ) (hK : 0 ≤ K_real) (hL1 : 0 < L₁) (hle : L₁ ≤ L₂) :
    canonB0 K_real L₂ ≤ canonB0 K_real L₁ := by
  unfold canonB0
  apply max_le_max_left 1
  apply Nat.ceil_mono
  exact div_le_div_of_nonneg_left hK (pow_pos hL1 2) (pow_le_pow_left₀ hL1.le hle 2)

/-- Canonical self-convolution / cross-convolution atom cap at preparation `p`, level `j`:
`canonCap K L j = (2 * 1.01^(j - 1) + 0.003) / (L * K)`. -/
def canonCap (K_real L : ℝ) (j : ℕ) : ℝ :=
  (2 * (1.01 : ℝ) ^ (j - 1) + 0.003) / (L * K_real)

lemma canonCap_nonneg (K_real L : ℝ) (j : ℕ) (hK : 0 ≤ K_real) (hL : 0 ≤ L) :
    0 ≤ canonCap K_real L j := by
  unfold canonCap; positivity

/-- Automatic discharge of Terms 3 & 4 of `canonical_prob_ok` on prefix length `2 * quota`
(`quota = poolSize K_real L j`, `b₀ = canonB0 K_real L`, `cap ≤ canonCap K_real L j`)
for all `1 ≤ K_real`, `2^20 ≤ L`, `1 ≤ j`, `(j : ℝ) ≤ 3 * (Real.log L / Real.log 2) + 1`! -/
lemma auto_prob_T3_T4 (K_real L cap : ℝ) (j : ℕ)
    (hK : 1 ≤ K_real) (hL : (2 : ℝ) ^ 20 ≤ L) (hj : 1 ≤ j)
    (hj_ub : (j : ℝ) ≤ 3 * (Real.log L / Real.log 2) + 1)
    (hcap0 : 0 ≤ cap) (hcap_le : cap ≤ canonCap K_real L j) :
    let M_pref := 2 * poolSize K_real L j
    ((M_pref : ℝ) / (canonB0 K_real L : ℝ) * ((M_pref : ℝ) * cap) ^ 15 ≤ 1) ∧
    ((M_pref : ℝ) * cap ≤ 1 / 20) := by
  dsimp only
  have hLp : 0 < L := (by positivity : (0 : ℝ) < (2 : ℝ) ^ 20).trans_le hL
  have hL1 : 1 ≤ L := (by norm_num : (1 : ℝ) ≤ (2 : ℝ) ^ 20).trans hL
  have hKp : 0 < K_real := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let u := Real.log L / Real.log 2
  have hu_ge : 20 ≤ u := by
    have hln := Real.log_le_log (by positivity) hL
    rw [Real.log_pow] at hln; push_cast at hln
    have := div_le_div_of_nonneg_right hln hlog2.le
    rwa [mul_div_cancel_right₀ _ hlog2.ne'] at this
  have hL_eq : L = (2 : ℝ) ^ u := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have : Real.log 2 * u = Real.log L := by dsimp only [u]; field_simp [hlog2.ne']
    rw [this, Real.exp_log hLp]
  -- Bound 1.01^(j - 1) ≤ L^(3/64)
  have h101_pow : (1.01 : ℝ) ^ (j - 1) ≤ L ^ (3 / 64 : ℝ) := by
    have h101 : (1.01 : ℝ) ≤ (2 : ℝ) ^ (1 / 64 : ℝ) := by
      have h1 : (1.01 : ℝ) ^ (64 : ℕ) ≤ 2 := by norm_num
      have h2 : ((2 : ℝ) ^ (1 / 64 : ℝ)) ^ (64 : ℕ) = 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      by_contra! hgt
      have hp := pow_lt_pow_left₀ hgt (by positivity) (show 64 ≠ 0 by norm_num)
      linarith
    have hj1 : ((j - 1 : ℕ) : ℝ) ≤ 3 * u := by
      rw [Nat.cast_sub hj]; push_cast; linarith
    calc
      (1.01 : ℝ) ^ (j - 1) ≤ ((2 : ℝ) ^ (1 / 64 : ℝ)) ^ (j - 1) :=
        pow_le_pow_left₀ (by norm_num) h101 (j - 1)
      _ = (2 : ℝ) ^ ((1 / 64 : ℝ) * ((j - 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      _ ≤ (2 : ℝ) ^ (u * (3 / 64 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = L ^ (3 / 64 : ℝ) := by rw [hL_eq, ← Real.rpow_mul (by norm_num)]
  -- Bound canonCap ≤ 3 * L^(-61/64) / K_real
  have hcap_bound : cap ≤ 3 * L ^ (-61 / 64 : ℝ) / K_real := by
    have h1 : 2 * (1.01 : ℝ) ^ (j - 1) + 0.003 ≤ 3 * L ^ (3 / 64 : ℝ) := by
      have : (1 : ℝ) ≤ L ^ (3 / 64 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
      linarith
    have hpow_sub : L ^ (3 / 64 : ℝ) / L = L ^ (-61 / 64 : ℝ) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one L, ← Real.rpow_add hLp]; norm_num
    refine hcap_le.trans ?_
    unfold canonCap
    calc
      (2 * (1.01 : ℝ) ^ (j - 1) + 0.003) / (L * K_real)
        ≤ (3 * L ^ (3 / 64 : ℝ)) / (L * K_real) :=
          div_le_div_of_nonneg_right h1 (by positivity)
      _ = 3 * (L ^ (3 / 64 : ℝ) / L) / K_real := by ring
      _ = 3 * L ^ (-61 / 64 : ℝ) / K_real := by rw [hpow_sub]
  -- Bound M_pref ≤ 4 * K_real * L^(1/32)
  have hM_le : ((2 * poolSize K_real L j : ℕ) : ℝ) ≤ 4 * K_real * L ^ (1 / 32 : ℝ) := by
    have hps := poolSize_le_base K_real L j hK hL1 hj
    push_cast; linarith
  -- Bound M_pref * cap ≤ 12 * L^(-59/64)
  have hMcap : ((2 * poolSize K_real L j : ℕ) : ℝ) * cap ≤ 12 * L ^ (-59 / 64 : ℝ) := by
    have hmul := mul_le_mul hM_le hcap_bound hcap0 (by positivity)
    have hpow_add : L ^ (1 / 32 : ℝ) * L ^ (-61 / 64 : ℝ) = L ^ (-59 / 64 : ℝ) := by
      rw [← Real.rpow_add hLp]; norm_num
    calc
      ((2 * poolSize K_real L j : ℕ) : ℝ) * cap
        ≤ (4 * K_real * L ^ (1 / 32 : ℝ)) * (3 * L ^ (-61 / 64 : ℝ) / K_real) := hmul
      _ = 12 * (L ^ (1 / 32 : ℝ) * L ^ (-61 / 64 : ℝ)) := by field_simp [hKp.ne']; ring
      _ = 12 * L ^ (-59 / 64 : ℝ) := by rw [hpow_add]
  have hL_neg : L ^ (-59 / 64 : ℝ) ≤ (2 : ℝ) ^ (-18 : ℝ) := by
    rw [hL_eq, ← Real.rpow_mul (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith
  have hT4 : ((2 * poolSize K_real L j : ℕ) : ℝ) * cap ≤ 1 / 20 := by
    calc
      ((2 * poolSize K_real L j : ℕ) : ℝ) * cap
        ≤ 12 * L ^ (-59 / 64 : ℝ) := hMcap
      _ ≤ 12 * (2 : ℝ) ^ (-18 : ℝ) := mul_le_mul_of_nonneg_left hL_neg (by norm_num)
      _ ≤ 1 / 20 := by
        rw [Real.rpow_neg (by norm_num)]
        have : (2 : ℝ) ^ (18 : ℝ) = (2 : ℝ) ^ (18 : ℕ) := by norm_num
        rw [this]; norm_num
  refine ⟨?_, hT4⟩
  -- Term 3: (M_pref / canonB0) * (M_pref * cap)^15 ≤ 1
  have hb0_ge : K_real / L ^ 2 ≤ (canonB0 K_real L : ℝ) := canonB0_ge K_real L
  have hb0_pos : (0 : ℝ) < (canonB0 K_real L : ℝ) := by exact_mod_cast canonB0_ge_one K_real L
  have hdiv_le : ((2 * poolSize K_real L j : ℕ) : ℝ) / (canonB0 K_real L : ℝ) ≤ 4 * L ^ (65 / 32 : ℝ) := by
    have h1 : ((2 * poolSize K_real L j : ℕ) : ℝ) / (canonB0 K_real L : ℝ) ≤
        (4 * K_real * L ^ (1 / 32 : ℝ)) / (K_real / L ^ 2) :=
      (div_le_div_of_nonneg_right hM_le hb0_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hb0_ge)
    have h2 : (4 * K_real * L ^ (1 / 32 : ℝ)) / (K_real / L ^ 2) = 4 * (L ^ (1 / 32 : ℝ) * L ^ (2 : ℝ)) := by
      have hL2 : L ^ (2 : ℝ) = L ^ (2 : ℕ) := by norm_num
      rw [hL2]; field_simp [hKp.ne', hLp.ne']
    have h3 : L ^ (1 / 32 : ℝ) * L ^ (2 : ℝ) = L ^ (65 / 32 : ℝ) := by
      rw [← Real.rpow_add hLp]; norm_num
    linarith
  -- Keep L inside the 15th power so L >= 2^20 cancels L^(65/32)
  have hpow15_L : (((2 * poolSize K_real L j : ℕ) : ℝ) * cap) ^ 15 ≤ (12 : ℝ) ^ 15 * L ^ (-885 / 64 : ℝ) := by
    calc
      (((2 * poolSize K_real L j : ℕ) : ℝ) * cap) ^ 15
        ≤ (12 * L ^ (-59 / 64 : ℝ)) ^ 15 := pow_le_pow_left₀ (by positivity) hMcap 15
      _ = (12 : ℝ) ^ 15 * (L ^ (-59 / 64 : ℝ)) ^ (15 : ℕ) := by rw [mul_pow]
      _ = (12 : ℝ) ^ 15 * L ^ (-885 / 64 : ℝ) := by
        rw [← Real.rpow_natCast (L ^ (-59 / 64 : ℝ)) 15, ← Real.rpow_mul hLp.le]; norm_num
  calc
    ((2 * poolSize K_real L j : ℕ) : ℝ) / (canonB0 K_real L : ℝ) *
        (((2 * poolSize K_real L j : ℕ) : ℝ) * cap) ^ 15
      ≤ (4 * L ^ (65 / 32 : ℝ)) * ((12 : ℝ) ^ 15 * L ^ (-885 / 64 : ℝ)) :=
        mul_le_mul hdiv_le hpow15_L (by positivity) (by positivity)
    _ = 4 * (12 : ℝ) ^ 15 * (L ^ (65 / 32 : ℝ) * L ^ (-885 / 64 : ℝ)) := by ring
    _ = 4 * (12 : ℝ) ^ 15 * L ^ (-755 / 64 : ℝ) := by rw [← Real.rpow_add hLp]; norm_num
    _ ≤ 4 * (12 : ℝ) ^ 15 * (2 : ℝ) ^ (-200 : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [hL_eq, ← Real.rpow_mul (by norm_num)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ ≤ 1 := by
        rw [Real.rpow_neg (by norm_num)]
        have : (2 : ℝ) ^ (200 : ℝ) = (2 : ℝ) ^ (200 : ℕ) := by norm_num
        rw [this]; norm_num

/-- Upgrade from `(1 + 1e-4) * (cap + δ_merge)` with `δ_merge = 1e-3 / (L * K)`
to the next-level cap `canonCap K L (j + 1)` when `1 ≤ j`. -/
lemma merge_cap_upgrade (K_real L : ℝ) (j : ℕ) (hK : 0 < K_real) (hL : 0 < L) (hj : 1 ≤ j) :
    (1 + (1e-4 : ℝ)) * (canonCap K_real L j + 1e-3 / (L * K_real)) ≤
      canonCap K_real L (j + 1) := by
  unfold canonCap
  have hLK : 0 < L * K_real := mul_pos hL hK
  have hpow_ge : (1 : ℝ) ≤ (1.01 : ℝ) ^ (j - 1) := one_le_pow₀ (by norm_num)
  have hsucc : (1.01 : ℝ) ^ (j + 1 - 1) = (1.01 : ℝ) * (1.01 : ℝ) ^ (j - 1) := by
    have : j + 1 - 1 = (j - 1) + 1 := by omega
    rw [this, pow_succ']
  rw [hsucc]
  have hrew : (1 + (1e-4 : ℝ)) * ((2 * (1.01 : ℝ) ^ (j - 1) + 0.003) / (L * K_real) + 1e-3 / (L * K_real)) =
      ((1 + (1e-4 : ℝ)) * (2 * (1.01 : ℝ) ^ (j - 1) + 0.004)) / (L * K_real) := by ring
  rw [hrew]
  apply div_le_div_of_nonneg_right _ hLK.le
  nlinarith

/-- Pool-size cushion across consecutive preparations `p - 1` and `p` for the §4 merge step:
`(poolSize K (L p) (d p) : ℝ) / 2 ≤ (poolSize K (L (p - 1)) j_prev : ℝ)`. -/
lemma poolSize_merge_cushion (K_real Lp Lprev : ℝ) (dp dprev j_prev : ℕ)
    (hK : 1 ≤ K_real) (hLp : (2 : ℝ) ^ 20 ≤ Lp) (hL_le : Lp ≤ Lprev)
    (hdp_lb : (2 : ℝ) ^ 71 * Lp * (Real.log Lp / Real.log 2) ≤ ((2 ^ 16 * 2 ^ dp : ℕ) : ℝ))
    (hdprev_ub : ((2 ^ 16 * 2 ^ dprev : ℕ) : ℝ) ≤ (2 : ℝ) ^ 72 * Lprev * (Real.log Lprev / Real.log 2))
    (hj_pos : 1 ≤ j_prev) (hj_le : j_prev ≤ dprev + 1)
    (hbase_prev : 2 ≤ Lprev ^ (1 / (32 * Real.sqrt (j_prev : ℝ)))) :
    (poolSize K_real Lp dp : ℝ) / 2 ≤ (poolSize K_real Lprev j_prev : ℝ) := by
  have hLp_pos : 0 < Lp := (by positivity : (0 : ℝ) < (2 : ℝ) ^ 20).trans_le hLp
  have hLprev_pos : 0 < Lprev := hLp_pos.trans_le hL_le
  by_cases hdp0 : dp = 0
  · subst hdp0
    have h1 : (poolSize K_real Lp 0 : ℝ) ≤ 2 * K_real := by
      unfold poolSize
      simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero, div_zero, Real.rpow_zero, mul_one]
      have hlt : (⌈K_real⌉₊ : ℝ) < K_real + 1 := Nat.ceil_lt_add_one (by linarith)
      linarith
    have h2 : K_real * 2 ≤ (poolSize K_real Lprev j_prev : ℝ) := by
      have hge := poolSize_ge K_real Lprev j_prev
      nlinarith
    linarith
  · have h2 := poolSize_ge K_real Lprev j_prev
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    let up := Real.log Lp / Real.log 2
    let uprev := Real.log Lprev / Real.log 2
    have hup_ge : 20 ≤ up := by
      have hln := Real.log_le_log (by positivity) hLp
      rw [Real.log_pow] at hln; push_cast at hln
      have := div_le_div_of_nonneg_right hln hlog2.le
      rwa [mul_div_cancel_right₀ _ hlog2.ne'] at this
    have hup_le_uprev : up ≤ uprev :=
      div_le_div_of_nonneg_right (Real.log_le_log hLp_pos hL_le) hlog2.le
    have hup_pos : 0 < up := by linarith
    have huprev_pos : 0 < uprev := by linarith
    have hdp_ge : up + Real.log up / Real.log 2 + 55 ≤ (dp : ℝ) := by
      have h55 : (2 : ℝ) ^ (55 : ℕ) * Lp * up ≤ (2 : ℝ) ^ dp := by
        have hcast : ((2 ^ 16 * 2 ^ dp : ℕ) : ℝ) = (2 : ℝ) ^ (16 : ℕ) * (2 : ℝ) ^ dp := by push_cast; ring
        rw [hcast] at hdp_lb
        have h71 : (2 : ℝ) ^ (71 : ℕ) * Lp * up = (2 : ℝ) ^ (16 : ℕ) * ((2 : ℝ) ^ (55 : ℕ) * Lp * up) := by ring
        nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (16 : ℕ) by positivity]
      have hln := Real.log_le_log (by positivity) h55
      rw [Real.log_mul (by positivity) hup_pos.ne', Real.log_mul (by positivity) hLp_pos.ne',
        Real.log_pow, Real.log_pow] at hln
      push_cast at hln
      have hdiv := div_le_div_of_nonneg_right hln hlog2.le
      rw [add_div, add_div, mul_div_cancel_right₀ _ hlog2.ne', mul_div_cancel_right₀ _ hlog2.ne'] at hdiv
      change 55 + up + Real.log up / Real.log 2 ≤ (dp : ℝ) at hdiv
      linarith
    have hj_ub : (j_prev : ℝ) ≤ uprev + Real.log uprev / Real.log 2 + 57 := by
      have h56 : (2 : ℝ) ^ dprev ≤ (2 : ℝ) ^ (56 : ℕ) * Lprev * uprev := by
        have hcast : ((2 ^ 16 * 2 ^ dprev : ℕ) : ℝ) = (2 : ℝ) ^ (16 : ℕ) * (2 : ℝ) ^ dprev := by push_cast; ring
        rw [hcast] at hdprev_ub
        have h72 : (2 : ℝ) ^ (72 : ℕ) * Lprev * uprev = (2 : ℝ) ^ (16 : ℕ) * ((2 : ℝ) ^ (56 : ℕ) * Lprev * uprev) := by ring
        nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (16 : ℕ) by positivity]
      have hln := Real.log_le_log (by positivity) h56
      rw [Real.log_mul (by positivity) huprev_pos.ne', Real.log_mul (by positivity) hLprev_pos.ne',
        Real.log_pow, Real.log_pow] at hln
      push_cast at hln
      have hdiv := div_le_div_of_nonneg_right hln hlog2.le
      rw [add_div, add_div, mul_div_cancel_right₀ _ hlog2.ne', mul_div_cancel_right₀ _ hlog2.ne'] at hdiv
      have hj_le_R : (j_prev : ℝ) ≤ (dprev : ℝ) + 1 := by exact_mod_cast hj_le
      change (dprev : ℝ) ≤ 56 + uprev + Real.log uprev / Real.log 2 at hdiv
      linarith
    have hmono : up / Real.sqrt (up + Real.log up / Real.log 2 + 57) ≤
        uprev / Real.sqrt (uprev + Real.log uprev / Real.log 2 + 57) := by
      have hA1 : 0 < up + Real.log up / Real.log 2 + 57 := by
        have : 0 ≤ Real.log up / Real.log 2 := div_nonneg (Real.log_nonneg (by linarith)) hlog2.le
        linarith
      have hA2 : 0 < uprev + Real.log uprev / Real.log 2 + 57 := by
        have : 0 ≤ Real.log uprev / Real.log 2 := div_nonneg (Real.log_nonneg (by linarith)) hlog2.le
        linarith
      rw [div_le_div_iff₀ (Real.sqrt_pos.2 hA1) (Real.sqrt_pos.2 hA2)]
      have hsq : (up * Real.sqrt (uprev + Real.log uprev / Real.log 2 + 57)) ^ 2 ≤
          (uprev * Real.sqrt (up + Real.log up / Real.log 2 + 57)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hA2.le, Real.sq_sqrt hA1.le]
        have hlog_diff : Real.log uprev / Real.log 2 - Real.log up / Real.log 2 ≤ 2 * (uprev - up) / up := by
          have hsub : Real.log uprev - Real.log up = Real.log (uprev / up) :=
            (Real.log_div huprev_pos.ne' hup_pos.ne').symm
          have hle1 : Real.log (uprev / up) ≤ uprev / up - 1 :=
            Real.log_le_sub_one_of_pos (div_pos huprev_pos hup_pos)
          have hlog2_half : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
          rw [← sub_div, hsub]
          have h1 : Real.log (uprev / up) / Real.log 2 ≤ (uprev / up - 1) / (1 / 2) := by
            have hnn : 0 ≤ uprev / up - 1 := by
              rw [sub_nonneg, one_le_div hup_pos]; exact hup_le_uprev
            exact (div_le_div_of_nonneg_right hle1 hlog2.le).trans
              (div_le_div_of_nonneg_left hnn (by norm_num) hlog2_half.le)
          have h2' : (uprev / up - 1) / (1 / 2) = 2 * (uprev - up) / up := by
            field_simp [hup_pos.ne']
          linarith
        have hlog_up_nn : 0 ≤ Real.log up / Real.log 2 :=
          div_nonneg (Real.log_nonneg (by linarith)) hlog2.le
        have h1 : up ^ 2 * (Real.log uprev / Real.log 2) ≤
            up ^ 2 * (Real.log up / Real.log 2) + 2 * up * (uprev - up) := by
          have := mul_le_mul_of_nonneg_left hlog_diff (sq_nonneg up)
          have hrew : up ^ 2 * (2 * (uprev - up) / up) = 2 * up * (uprev - up) := by
            field_simp [hup_pos.ne']
          linarith
        have hp_a : 0 ≤ (uprev - up) * (up * uprev) :=
          mul_nonneg (sub_nonneg.2 hup_le_uprev) (mul_nonneg hup_pos.le huprev_pos.le)
        have hp_b : 0 ≤ (uprev - up) * ((uprev + up) * (Real.log up / Real.log 2)) :=
          mul_nonneg (sub_nonneg.2 hup_le_uprev) (mul_nonneg (by linarith) hlog_up_nn)
        have hp_c : 0 ≤ (uprev - up) * (57 * (uprev + up) - 2 * up) :=
          mul_nonneg (sub_nonneg.2 hup_le_uprev) (by linarith)
        linarith [show uprev ^ 2 * (up + Real.log up / Real.log 2 + 57) -
          (up ^ 2 * uprev + (up ^ 2 * (Real.log up / Real.log 2) + 2 * up * (uprev - up)) + 57 * up ^ 2) =
          (uprev - up) * (up * uprev) + (uprev - up) * ((uprev + up) * (Real.log up / Real.log 2)) +
          (uprev - up) * (57 * (uprev + up) - 2 * up) by ring]
      nlinarith [sq_nonneg (up * Real.sqrt (uprev + Real.log uprev / Real.log 2 + 57) -
        uprev * Real.sqrt (up + Real.log up / Real.log 2 + 57)),
        mul_nonneg hup_pos.le (Real.sqrt_nonneg (uprev + Real.log uprev / Real.log 2 + 57)),
        mul_nonneg huprev_pos.le (Real.sqrt_nonneg (up + Real.log up / Real.log 2 + 57))]
    have hdiff : up / Real.sqrt (dp : ℝ) - uprev / Real.sqrt (j_prev : ℝ) ≤ 1 := by
      have hA : 75 ≤ up + Real.log up / Real.log 2 + 55 := by
        have : 0 ≤ Real.log up / Real.log 2 := div_nonneg (Real.log_nonneg (by linarith)) hlog2.le
        linarith
      have hA_pos : 0 < up + Real.log up / Real.log 2 + 55 := by linarith
      have hj_pos_R : (0 : ℝ) < (j_prev : ℝ) := by exact_mod_cast hj_pos
      have hterm1 : up / Real.sqrt (dp : ℝ) ≤ up / Real.sqrt (up + Real.log up / Real.log 2 + 55) :=
        div_le_div_of_nonneg_left hup_pos.le (Real.sqrt_pos.2 hA_pos) (Real.sqrt_le_sqrt hdp_ge)
      have hterm2 : uprev / Real.sqrt (uprev + Real.log uprev / Real.log 2 + 57) ≤ uprev / Real.sqrt (j_prev : ℝ) :=
        div_le_div_of_nonneg_left huprev_pos.le (Real.sqrt_pos.2 hj_pos_R) (Real.sqrt_le_sqrt hj_ub)
      have hgap : up / Real.sqrt (up + Real.log up / Real.log 2 + 55) -
          up / Real.sqrt (up + Real.log up / Real.log 2 + 57) ≤ 1 := by
        set A := up + Real.log up / Real.log 2 + 55
        have hsA : 0 < Real.sqrt A := Real.sqrt_pos.2 hA_pos
        have hsA2 : 0 < Real.sqrt (A + 2) := Real.sqrt_pos.2 (by linarith)
        have hdiff_sqrt : Real.sqrt (A + 2) - Real.sqrt A = 2 / (Real.sqrt (A + 2) + Real.sqrt A) := by
          rw [eq_div_iff (by positivity)]
          have : (Real.sqrt (A + 2) - Real.sqrt A) * (Real.sqrt (A + 2) + Real.sqrt A) =
              (Real.sqrt (A + 2)) ^ 2 - (Real.sqrt A) ^ 2 := by ring
          rw [this, Real.sq_sqrt (by linarith), Real.sq_sqrt hA_pos.le]; ring
        have hrew : up / Real.sqrt A - up / Real.sqrt (A + 2) =
            up * (Real.sqrt (A + 2) - Real.sqrt A) / (Real.sqrt A * Real.sqrt (A + 2)) := by
          field_simp [hsA.ne', hsA2.ne']
        have hA57 : up + Real.log up / Real.log 2 + 57 = A + 2 := by dsimp only [A]; ring
        rw [hA57, hrew, hdiff_sqrt]
        have hden : 2 * A ≤ (Real.sqrt (A + 2) + Real.sqrt A) * (Real.sqrt A * Real.sqrt (A + 2)) := by
          have hsA_le : Real.sqrt A ≤ Real.sqrt (A + 2) := Real.sqrt_le_sqrt (by linarith)
          have hsq : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hA_pos.le
          have hsA_ge : 1 ≤ Real.sqrt A := by rw [Real.one_le_sqrt]; linarith
          have hAA2 : A ≤ Real.sqrt A * Real.sqrt (A + 2) := by
            calc A = Real.sqrt A * Real.sqrt A := hsq.symm
              _ ≤ Real.sqrt A * Real.sqrt (A + 2) := mul_le_mul_of_nonneg_left hsA_le hsA.le
          have h2_le : (2 : ℝ) ≤ Real.sqrt (A + 2) + Real.sqrt A := by linarith [hsA_ge, hsA_le]
          exact mul_le_mul h2_le hAA2 hA_pos.le (by positivity)
        have hrew2 : up * (2 / (Real.sqrt (A + 2) + Real.sqrt A)) / (Real.sqrt A * Real.sqrt (A + 2)) =
            (2 * up) / ((Real.sqrt (A + 2) + Real.sqrt A) * (Real.sqrt A * Real.sqrt (A + 2))) := by
          rw [← mul_div_assoc, div_div, mul_comm up 2]
        rw [hrew2, div_le_one (by positivity)]
        have : up ≤ A := by
          have : 0 ≤ Real.log up / Real.log 2 := div_nonneg (Real.log_nonneg (by linarith)) hlog2.le
          linarith
        linarith
      linarith
    have hpow_ratio : Lp ^ (1 / (32 * Real.sqrt (dp : ℝ))) ≤
        (4 / 3 : ℝ) * Lprev ^ (1 / (32 * Real.sqrt (j_prev : ℝ))) := by
      have hLp_eq : Lp = (2 : ℝ) ^ up := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        have : Real.log 2 * up = Real.log Lp := by dsimp only [up]; field_simp [hlog2.ne']
        rw [this, Real.exp_log hLp_pos]
      have hLprev_eq : Lprev = (2 : ℝ) ^ uprev := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        have : Real.log 2 * uprev = Real.log Lprev := by dsimp only [uprev]; field_simp [hlog2.ne']
        rw [this, Real.exp_log hLprev_pos]
      rw [hLp_eq, hLprev_eq, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
      have h2_le : (2 : ℝ) ^ (1 / 32 : ℝ) ≤ (4 / 3 : ℝ) := by
        have h1 : (2 : ℝ) ≤ (4 / 3 : ℝ) ^ (32 : ℕ) := by norm_num
        have h2' : ((2 : ℝ) ^ (1 / 32 : ℝ)) ^ (32 : ℕ) = 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        by_contra! hgt
        have hpow := pow_lt_pow_left₀ hgt (by norm_num) (show 32 ≠ 0 by norm_num)
        linarith
      calc
        (2 : ℝ) ^ (up * (1 / (32 * Real.sqrt (dp : ℝ))))
          ≤ (2 : ℝ) ^ (1 / 32 + uprev * (1 / (32 * Real.sqrt (j_prev : ℝ)))) := by
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            have h_a : up * (1 / (32 * Real.sqrt (dp : ℝ))) = (up / Real.sqrt (dp : ℝ)) / 32 := by ring
            have h_b : uprev * (1 / (32 * Real.sqrt (j_prev : ℝ))) = (uprev / Real.sqrt (j_prev : ℝ)) / 32 := by ring
            linarith
        _ = (2 : ℝ) ^ (1 / 32 : ℝ) * (2 : ℝ) ^ (uprev * (1 / (32 * Real.sqrt (j_prev : ℝ)))) :=
            Real.rpow_add (by norm_num) _ _
        _ ≤ (4 / 3 : ℝ) * (2 : ℝ) ^ (uprev * (1 / (32 * Real.sqrt (j_prev : ℝ)))) :=
            mul_le_mul_of_nonneg_right h2_le (by positivity)
    have hps_ub : (poolSize K_real Lp dp : ℝ) ≤ K_real * Lp ^ (1 / (32 * Real.sqrt (dp : ℝ))) + 1 := by
      unfold poolSize
      exact (Nat.ceil_lt_add_one (by positivity)).le
    have hK_pow_ge : 2 ≤ K_real * Lprev ^ (1 / (32 * Real.sqrt (j_prev : ℝ))) := by nlinarith
    have h1' : (poolSize K_real Lp dp : ℝ) / 2 ≤
        (4 / 3 : ℝ) / 2 * (K_real * Lprev ^ (1 / (32 * Real.sqrt (j_prev : ℝ)))) + 1 / 2 := by
      have : K_real * Lp ^ (1 / (32 * Real.sqrt (dp : ℝ))) ≤
          (4 / 3 : ℝ) * (K_real * Lprev ^ (1 / (32 * Real.sqrt (j_prev : ℝ)))) := by
        nlinarith
      linarith
    linarith

/-- Convert the exact rejection bound from `adaptive_step_exists_full` into the canonical
row form `r.eps ≤ 102400 * (j^2 * K / (θ * L * Wold)) * (R_ord / K^2) + 386 * (1 / L^2 + n^(-1/10))`. -/
lemma rejection_eps_to_row_form (r_eps K_real L Wold n_real θ R_ord α Δw Δr s₀ : ℝ) (N quota j : ℕ)
    (hK : 1 ≤ K_real) (hL : 1 ≤ L) (hWold : 0 < Wold) (hn : 1 ≤ n_real) (hθ : 0 < θ)
    (hR_nn : 0 ≤ R_ord) (hN : 1 ≤ N) (hquota : 1 ≤ quota) (hj : 1 ≤ j)
    (hα : α * (N : ℝ) = 2 * (quota : ℝ))
    (hN_theta : (1 / 1600 : ℝ) * θ * L * K_real / (j : ℝ) ^ 2 ≤ (N : ℝ))
    (hΔw_term : 16 * α / Wold * (2 * Δw) / (quota : ℝ) ≤ 256 / L ^ 2)
    (hs0_term : 16 * α / Wold * ((N : ℝ) * (2 * s₀)) / (quota : ℝ) ≤ 128 / L ^ 2)
    (hΔr_term : Δr / (quota : ℝ) ≤ 2 / L ^ 2)
    (heps : r_eps ≤ (16 * α / Wold * (2 * (R_ord + Δw) + (N : ℝ) * (2 * s₀)) + Δr) / (quota : ℝ)) :
    r_eps ≤ 102400 * ((j : ℝ) ^ 2 * K_real / (θ * L * Wold)) * (R_ord / K_real ^ 2) +
      386 * (1 / L ^ 2 + n_real ^ (-1 / 10 : ℝ)) := by
  have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hqp : (0 : ℝ) < (quota : ℝ) := by exact_mod_cast hquota
  have hKp : 0 < K_real := by linarith
  have hLp : 0 < L := by linarith
  have hjp : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hsplit : (16 * α / Wold * (2 * (R_ord + Δw) + (N : ℝ) * (2 * s₀)) + Δr) / (quota : ℝ) =
      (32 * α / (Wold * (quota : ℝ))) * R_ord +
      16 * α / Wold * (2 * Δw) / (quota : ℝ) +
      16 * α / Wold * ((N : ℝ) * (2 * s₀)) / (quota : ℝ) +
      Δr / (quota : ℝ) := by ring
  have hα_div : α / (quota : ℝ) = 2 / (N : ℝ) := by
    rw [div_eq_div_iff hqp.ne' hNp.ne']; linarith
  have hR_coeff : 32 * α / (Wold * (quota : ℝ)) ≤
      102400 * ((j : ℝ) ^ 2 * K_real / (θ * L * Wold)) / K_real ^ 2 := by
    have hrew1 : 32 * α / (Wold * (quota : ℝ)) = 64 / (Wold * (N : ℝ)) := by
      calc
        32 * α / (Wold * (quota : ℝ)) = 32 / Wold * (α / (quota : ℝ)) := by ring
        _ = 32 / Wold * (2 / (N : ℝ)) := by rw [hα_div]
        _ = 64 / (Wold * (N : ℝ)) := by ring
    have hrew2 : 102400 * ((j : ℝ) ^ 2 * K_real / (θ * L * Wold)) / K_real ^ 2 =
        64 / (Wold * ((1 / 1600 : ℝ) * θ * L * K_real / (j : ℝ) ^ 2)) := by
      field_simp [hKp.ne', hLp.ne', hWold.ne', hθ.ne', hjp.ne']
      ring
    rw [hrew1, hrew2]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact mul_le_mul_of_nonneg_left hN_theta hWold.le
  have hR_term : (32 * α / (Wold * (quota : ℝ))) * R_ord ≤
      102400 * ((j : ℝ) ^ 2 * K_real / (θ * L * Wold)) * (R_ord / K_real ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_right hR_coeff hR_nn
    linarith [show 102400 * ((j : ℝ) ^ 2 * K_real / (θ * L * Wold)) / K_real ^ 2 * R_ord =
      102400 * ((j : ℝ) ^ 2 * K_real / (θ * L * Wold)) * (R_ord / K_real ^ 2) by ring]
  have hn_nn : (0 : ℝ) ≤ n_real ^ (-1 / 10 : ℝ) := Real.rpow_nonneg (by linarith [hn]) _
  linarith [show 256 / L ^ 2 + 128 / L ^ 2 + 2 / L ^ 2 = 386 * (1 / L ^ 2) by ring]

/-- Automatic pair-slack discharge: `(canonBMult (2 * quota) : ℝ) * L * K_real ≤ 1e-3 * (quota : ℝ)^2`
whenever `1 ≤ K_real`, `1 ≤ L`, `L^2 ≤ K_real`, and `2^28 * K_real ≤ quota`. -/
lemma auto_pair_slack (K_real L : ℝ) (quota : ℕ)
    (hK : 1 ≤ K_real) (hL : 1 ≤ L) (hKL2 : L ^ 2 ≤ K_real)
    (hq_ge : (2 : ℝ) ^ 28 * K_real ≤ (quota : ℝ)) :
    (canonBMult (2 * quota) : ℝ) * L * K_real ≤ 1e-3 * (quota : ℝ) ^ 2 := by
  have hq1 : (1 : ℝ) ≤ (quota : ℝ) := by linarith
  have hqp : (0 : ℝ) < (quota : ℝ) := by linarith
  have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt (quota : ℝ) := by rwa [Real.one_le_sqrt]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_half : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hbm : (canonBMult (2 * quota) : ℝ) ≤ 32 * Real.sqrt (quota : ℝ) := by
    unfold canonBMult
    rw [Nat.cast_max]
    apply max_le
    · push_cast; linarith
    · set X := Real.log (10 * ((2 * quota : ℕ) : ℝ) + 1) / Real.log 2
      have hX_nn : 0 ≤ X := by
        dsimp only [X]
        exact div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (2 * quota)])) hlog2.le
      have hceil : (⌈X⌉₊ : ℝ) ≤ X + 1 := (Nat.ceil_lt_add_one hX_nn).le
      have harg : 10 * ((2 * quota : ℕ) : ℝ) + 1 ≤ (5 * Real.sqrt (quota : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hqp.le]; push_cast; linarith
      have hln1 : Real.log (10 * ((2 * quota : ℕ) : ℝ) + 1) ≤ 10 * Real.sqrt (quota : ℝ) := by
        have h1 := Real.log_le_log (by positivity) harg
        rw [Real.log_pow, Nat.cast_ofNat] at h1
        have h2 := Real.log_le_sub_one_of_pos (show 0 < 5 * Real.sqrt (quota : ℝ) by positivity)
        linarith
      have hX_le : X ≤ 20 * Real.sqrt (quota : ℝ) := by
        dsimp only [X]
        rw [div_le_iff₀ hlog2]
        nlinarith
      linarith
  have hL_le : L ≤ Real.sqrt (quota : ℝ) / (2 : ℝ) ^ 14 := by
    rw [le_div_iff₀ (by positivity)]
    have hsq : (L * (2 : ℝ) ^ 14) ^ 2 ≤ (quota : ℝ) := by
      have : (L * (2 : ℝ) ^ 14) ^ 2 = (2 : ℝ) ^ 28 * L ^ 2 := by ring
      rw [this]; nlinarith
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity)] at hrt
  have hK_le : K_real ≤ (quota : ℝ) / (2 : ℝ) ^ 28 := by linarith
  calc
    (canonBMult (2 * quota) : ℝ) * L * K_real
      ≤ (32 * Real.sqrt (quota : ℝ)) * (Real.sqrt (quota : ℝ) / (2 : ℝ) ^ 14) * ((quota : ℝ) / (2 : ℝ) ^ 28) := by
        have h1 := mul_le_mul hbm hL_le (by positivity) (by positivity)
        exact mul_le_mul h1 hK_le (by positivity) (by positivity)
    _ = (1 / (2 : ℝ) ^ 37) * ((Real.sqrt (quota : ℝ) * Real.sqrt (quota : ℝ)) * (quota : ℝ)) := by ring
    _ = (1 / (2 : ℝ) ^ 37) * (quota : ℝ) ^ 2 := by rw [Real.mul_self_sqrt hqp.le]; ring
    _ ≤ 1e-3 * (quota : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg (quota : ℝ))

/-- Upgrade `(1 + 1e-4) * (2 * 1.01^(d - 1) / (L * K) + 1e-3 / (L * K)) ≤ 2 * 1.01^d / (L * K)`
for `1 ≤ d`, giving the exact §4 merge proposal atom cap `2 * 1.01^d / (L * K)`. -/
lemma merge_proposal_cap_upgrade (K_real L : ℝ) (d : ℕ) (hK : 0 < K_real) (hL : 0 < L) (hd : 1 ≤ d) :
    (1 + (1e-4 : ℝ)) * (2 * (1.01 : ℝ) ^ (d - 1) / (L * K_real) + 1e-3 / (L * K_real)) ≤
      2 * (1.01 : ℝ) ^ d / (L * K_real) := by
  have hLK : 0 < L * K_real := mul_pos hL hK
  have h1 : (1 : ℝ) ≤ (1.01 : ℝ) ^ (d - 1) := one_le_pow₀ (by norm_num)
  have hd_eq : (1.01 : ℝ) ^ d = (1.01 : ℝ) * (1.01 : ℝ) ^ (d - 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    simp [pow_succ']
  rw [hd_eq]
  have hrew : (1 + (1e-4 : ℝ)) * (2 * (1.01 : ℝ) ^ (d - 1) / (L * K_real) + 1e-3 / (L * K_real)) =
      ((1 + (1e-4 : ℝ)) * (2 * (1.01 : ℝ) ^ (d - 1) + 1e-3)) / (L * K_real) := by ring
  rw [hrew]
  apply div_le_div_of_nonneg_right _ hLK.le
  nlinarith

/-- Crude rejection cap `16 * (B + 2 * s₀) / Wold ≤ (1e-4) / 4` from `2^28 * K_real ≤ Wold`. -/
lemma crude_of_Wold_ge (K_real B_real s₀ Wold : ℝ)
    (hK : 1 ≤ K_real) (hB : B_real ≤ 128 * K_real) (hs0 : s₀ ≤ 2 * K_real)
    (hW : (2 : ℝ) ^ 28 * K_real ≤ Wold) :
    16 * (B_real + 2 * s₀) / Wold ≤ (1e-4 : ℝ) / 4 := by
  have hW_pos : 0 < Wold := by linarith
  rw [div_le_iff₀ hW_pos]
  nlinarith

end
end MultiplicationBudget.RollingFourier

module
public import RollingFourier.AdaptiveStep
public import RollingFourier.PreparationTrace
public import RollingFourier.RollingRows
public import RollingFourier.RetainedLawChecks
public import RollingFourier.FinalPoolRates
public import RollingFourier.GlobalExponent
public import RollingFourier.SamplingCharge
public import RollingFourier.Main

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open MeasureTheory Finset OriginalOuter OriginalIndex WeightedSinc DiscreteFourier ActivationBudget ActivationPartition CutRanks Variations Specialization ProjectiveSections LocalFlags
open scoped NNReal
noncomputable section

/-- If every value of `x` lies in `V`, then any `z ∉ V` has zero atom mass. -/
lemma atom_eq_zero_of_not_mem {A : Type} [Fintype A] (w : A → ℝ) (x : A → ℤ)
    (V : Finset ℤ) (hV : ∀ a, x a ∈ V) {z : ℤ} (hz : z ∉ V) :
    OriginalOuter.atom w x z = 0 := by
  unfold OriginalOuter.atom
  apply Finset.sum_eq_zero
  intro a _
  have hne : x a ≠ z := fun h => hz (h ▸ hV a)
  simp [hne]

/-- Pointwise atom mass of a convolution `p.combine q` is bounded by the uniform singleton mass of `p`. -/
lemma atom_combine_le_of_singleton (p q : Law) (M : ℝ)
    (h : ∀ y : ℤ, setMass p.w p.x {y} ≤ M) (z : ℤ) :
    OriginalOuter.atom (p.combine q).w (p.combine q).x z ≤ M := by
  unfold OriginalOuter.atom Law.combine prodWeight
  rw [Fintype.sum_prod_type_right]
  calc
    (∑ b : q.A, ∑ a : p.A, if p.x a + q.x b = z then p.w a * q.w b else 0)
      = ∑ b : q.A, q.w b * setMass p.w p.x {z - q.x b} := by
        apply Finset.sum_congr rfl
        intro b _
        unfold setMass
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        by_cases heq : p.x a + q.x b = z
        · have hsub : p.x a = z - q.x b := by omega
          simp [hsub, mul_comm]
        · have hsub : p.x a ≠ z - q.x b := by omega
          simp [heq, hsub]
    _ ≤ ∑ b : q.A, q.w b * M := by
        apply Finset.sum_le_sum
        intro b _
        exact mul_le_mul_of_nonneg_left (h (z - q.x b)) (q.nonneg b)
    _ = M := by
        rw [← Finset.sum_mul, q.total, one_mul]

/-- Uniform source law on a nonempty finite set `P ⊆ ℕ` assigns mass at most `|U| / |P|` to any `U : Finset ℤ`. -/
lemma sourceLaw_setMass_le (P : Finset ℕ) (hP : 0 < P.card) (U : Finset ℤ) :
    setMass (sourceLaw P hP).w (sourceLaw P hP).x U ≤ (U.card : ℝ) / (P.card : ℝ) := by
  classical
  unfold setMass sourceLaw prefixWeight
  simp only [Fintype.card_coe]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have hcard : (Finset.univ.filter (fun a : P => (a.val : ℤ) ∈ U)).card ≤ U.card := by
    refine Finset.card_le_card_of_injOn (fun a : P => (a.val : ℤ)) ?_ ?_
    · intro a ha
      exact (Finset.mem_filter.1 ha).2
    · intro a₁ _ a₂ _ heq
      exact Subtype.ext (Int.ofNat.inj heq)
  exact div_le_div_of_nonneg_right (Nat.cast_le.2 hcard) (Nat.cast_nonneg P.card)

/-- Small-set mass bound for an equal mixture `mixtureLaw p q`. -/
lemma mixtureLaw_setMass (p q : Law) (U : Finset ℤ) :
    setMass (mixtureLaw p q).w (mixtureLaw p q).x U =
      (setMass p.w p.x U + setMass q.w q.x U) / 2 := by
  unfold setMass mixtureLaw
  rw [Fintype.sum_sum_type]
  have h1 : (∑ a : p.A, if p.x a ∈ U then p.w a / 2 else 0) =
      (∑ a : p.A, if p.x a ∈ U then p.w a else 0) / 2 := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro a _
    split_ifs <;> simp
  have h2 : (∑ b : q.A, if q.x b ∈ U then q.w b / 2 else 0) =
      (∑ b : q.A, if q.x b ∈ U then q.w b else 0) / 2 := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro b _
    split_ifs <;> simp
  have heq : (∑ a : p.A, if (Sum.elim p.x q.x) (Sum.inl a) ∈ U then Sum.elim (fun i => p.w i / 2) (fun i => q.w i / 2) (Sum.inl a) else 0) +
      (∑ b : q.A, if (Sum.elim p.x q.x) (Sum.inr b) ∈ U then Sum.elim (fun i => p.w i / 2) (fun i => q.w i / 2) (Sum.inr b) else 0) =
      (∑ a : p.A, if p.x a ∈ U then p.w a / 2 else 0) + (∑ b : q.A, if q.x b ∈ U then q.w b / 2 else 0) := rfl
  change (∑ a : p.A, if (Sum.elim p.x q.x) (Sum.inl a) ∈ U then Sum.elim (fun i => p.w i / 2) (fun i => q.w i / 2) (Sum.inl a) else 0) +
      (∑ b : q.A, if (Sum.elim p.x q.x) (Sum.inr b) ∈ U then Sum.elim (fun i => p.w i / 2) (fun i => q.w i / 2) (Sum.inr b) else 0) = _
  rw [heq, h1, h2, ← add_div]

/-- Exact support and small-set mass of `originalMixtures G i` when `G i` and `G 1` are nonempty. -/
lemma originalMixtures_props (G : ℕ → Finset ℕ) (i : ℕ) (S : Finset ℕ) (M : ℕ)
    (hGi : 0 < (G i).card) (hG1 : 0 < (G 1).card)
    (hsub_i : G i ⊆ S) (hsub_1 : G 1 ⊆ S)
    (hpos_i : ∀ z ∈ G i, 0 < z ∧ z ≤ M)
    (hpos_1 : ∀ z ∈ G 1, 0 < z ∧ z ≤ M) :
    (∃ x : (originalMixtures G i).A → ℕ,
      (∀ a, (originalMixtures G i).x a = (x a : ℤ)) ∧
      (∀ a, x a ∈ S ∧ 0 < x a ∧ x a ≤ M)) ∧
    (∀ U : Finset ℤ,
      setMass (originalMixtures G i).w (originalMixtures G i).x U ≤
        ((U.card : ℝ) / ((G i).card : ℝ) + (U.card : ℝ) / ((G 1).card : ℝ)) / 2) := by
  unfold originalMixtures
  have h1 : sourceLawOrOne (G i) = sourceLaw (G i) hGi := by
    unfold sourceLawOrOne; rw [dite_eq_left hGi]
  have h2 : sourceLawOrOne (G 1) = sourceLaw (G 1) hG1 := by
    unfold sourceLawOrOne; rw [dite_eq_left hG1]
  rw [h1, h2]
  constructor
  · refine ⟨Sum.elim (fun a => a.val) (fun b => b.val), ?_, ?_⟩
    · intro a
      cases a <;> rfl
    · intro a
      cases a with
      | inl a => exact ⟨hsub_i a.property, (hpos_i a.val a.property).1, (hpos_i a.val a.property).2⟩
      | inr b => exact ⟨hsub_1 b.property, (hpos_1 b.val b.property).1, (hpos_1 b.val b.property).2⟩
  · intro U
    rw [mixtureLaw_setMass]
    have hm1 := sourceLaw_setMass_le (G i) hGi U
    have hm2 := sourceLaw_setMass_le (G 1) hG1 U
    linarith

/-- Monotonicity of `replayPrefix` over `k` steps. -/
lemma replayPrefix_subset {K : Type} [Field K] [CharZero K]
    {P : Route K} {n bound pos : ℕ} (valid : P.Valid bound n)
    (s : Reach P pos) (act : ℕ → Option (ℕ × ℕ)) (k : ℕ) (hk : pos + k ≤ n) :
    s.val ⊆ (replayPrefix valid s act k hk).val := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih => exact (ih (by omega)).trans (replayPrefix_mono valid s act k hk)

lemma reach_cast_val {K : Type} [Field K] [CharZero K] {P : Route K} {a b : ℕ}
    (h : a = b) (s : Reach P a) : (h ▸ s).val = s.val := by
  subst h; rfl

/-- Iterating `k` sparse warm-up blocks on `replayPrefix` multiplies the `D`-th largest
pivot threshold by `2^k`. -/
theorem actual_warmup_blocks {K : Type} [Field K] [CharZero K]
    {P : Route K} {n bound pos : ℕ} (valid : P.Valid bound n)
    (s : Reach P pos) (D M k step : ℕ) (hbound : pos + k * step ≤ n)
    (havail : ∀ j < k, ∃ G : Finset ℕ,
      (∀ i < step, i ∈ G → P.loss ⊤ (pos + j * step + i) < D) ∧
      D ≤ ((range step).filter fun i => i ∈ G).card)
    (hstart : D ≤ (s.val.filter fun a => M ≤ a).card) :
    ∃ s' : Reach P (pos + k * step),
      s.val ⊆ s'.val ∧
      D ≤ (s'.val.filter fun a => 2 ^ k * M ≤ a).card := by
  induction k with
  | zero =>
    have h0 : pos = pos + 0 * step := by simp
    refine ⟨h0 ▸ s, ?_, ?_⟩
    · rw [reach_cast_val]
    · rw [reach_cast_val]; simpa using hstart
  | succ k ih =>
    have hprev_bound : pos + k * step ≤ n := by nlinarith
    obtain ⟨s_k, hsub_k, hM_k⟩ := ih hprev_bound (fun j hj => havail j (by omega))
    obtain ⟨G, hG_loss, hG_card⟩ := havail k (Nat.lt_succ_self k)
    have hstep_bound : (pos + k * step) + step ≤ n := by
      have : pos + (k + 1) * step = (pos + k * step) + step := by ring
      omega
    have hnext := actual_sparse_warmup valid s_k (fun _ => none) step D (2 ^ k * M) hstep_bound G
      hG_loss (fun _ _ _ => rfl) hM_k hG_card
    have hsub_step := replayPrefix_subset valid s_k (fun _ => none) step hstep_bound
    have heq : (pos + k * step) + step = pos + (k + 1) * step := by ring
    refine ⟨heq ▸ replayPrefix valid s_k (fun _ => none) step hstep_bound, ?_, ?_⟩
    · rw [reach_cast_val]
      exact hsub_k.trans hsub_step
    · rw [reach_cast_val]
      have h2 : 2 * (2 ^ k * M) = 2 ^ (k + 1) * M := by rw [pow_succ]; ring
      simpa [h2] using hnext

/-- Per-level adaptive window specification (gate schedule, quota, empirical check parameters,
and probability budget `< 1`). -/
structure LevelSpec {K : Type} [Field K] [CharZero K] (P : Route K) (n D : ℕ) where
  gate : ℕ → ℕ
  hg : StrictMono gate
  N : ℕ
  cut : ℕ
  quota : ℕ
  hgate : ∀ i < N, gate i < cut
  hquota : 0 < quota
  hN : 0 < N
  h2qN : 2 * quota ≤ N
  C : ℝ
  Wold : ℝ
  s₀ : ℝ
  hC : 0 ≤ C
  hWold : 0 < Wold
  hs₀ : 0 ≤ s₀
  B : ℝ≥0
  α : ℝ
  ε : ℝ
  Δw : ℝ
  Δr : ℝ
  hα0 : 0 ≤ α
  hα1 : α ≤ 1 / 2
  hα : α * (N : ℝ) = 2 * quota
  hε0 : 0 < ε
  hε1 : ε ≤ 1 / 2
  hΔw : 0 ≤ Δw
  hΔr : 0 ≤ Δr
  hcrude : C * ((B : ℝ) + 2 * s₀) / Wold ≤ ε / 4
  cap : ℝ
  hcap0 : 0 ≤ cap
  b₀ : ℕ
  bmax : ℕ
  b_mult : ℕ
  δ : ℝ
  s_cut : ℝ
  η_freq : ℝ
  hδ : 0 ≤ δ
  hs_cut : 0 < s_cut
  hη_freq : 0 < η_freq
  Δ_pair : ℕ → ℝ
  hΔ_pair : ∀ T ∈ Icc quota (2 * quota), 0 ≤ Δ_pair T

/-- Probability budget `< 1` for a `LevelSpec` at scale threshold `M`. -/
def LevelSpec.ProbOk {K : Type} [Field K] [CharZero K] {P : Route K} {n D : ℕ}
    (sp : LevelSpec P n D) (M : ℕ) : Prop :=
  let V := Icc (0 : ℤ) (4 * (M : ℤ))
  let η_emp :=
    (∑ c ∈ Icc sp.b₀ sp.bmax,
      (sp.N.choose (16 * c) : ℝ) * ((16 * c).choose c : ℝ) * ((c : ℝ) * sp.cap) ^ (15 * c)) +
    (sp.N.choose (sp.b_mult + 1) : ℝ) * sp.cap ^ sp.b_mult +
    (∑ T ∈ Icc sp.quota (2 * sp.quota), (4 * Real.exp (-(T : ℝ) * sp.δ ^ 2 / 8)) / sp.η_freq) +
    (∑ T ∈ Icc sp.quota (2 * sp.quota),
      (V.card : ℝ) * Real.exp (-(sp.Δ_pair T) ^ 2 / (2 * (T : ℝ) * (sp.b_mult : ℝ) ^ 2)))
  Real.exp (-(sp.quota : ℝ) ^ 2 / (8 * (sp.N : ℝ))) +
  Real.exp (-(sp.ε * (sp.quota : ℝ) / 2) ^ 2 / (2 * (sp.N : ℝ))) +
  (η_emp + (Real.exp (-sp.Δw ^ 2 / (2 * (sp.N : ℝ) * (sp.B : ℝ) ^ 2)) +
    Real.exp (-sp.Δr ^ 2 / (2 * (sp.N : ℝ))))) < 1

/-- Single adaptive step wrapper consuming a `LevelSpec` and upgrading the empirical pair check
to all `z : ℤ` via `atom_eq_zero_of_not_mem`. -/
theorem adaptive_level_step {K : Type} [Field K] [CharZero K]
    {P : Route K} {n bound pos D M : ℕ} (valid : P.Valid bound n) (s : Reach P pos)
    (sp : LevelSpec P n D) (hcut : pos + sp.cut ≤ n)
    (p q : Law) (xp : p.A → ℕ) (yq : q.A → ℕ)
    (hxp_eq : ∀ a, p.x a = (xp a : ℤ)) (hyq_eq : ∀ b, q.x b = (yq b : ℤ))
    (hM : D ≤ (s.val.filter fun a => M ≤ a).card)
    (hcost : ∀ i, pos + sp.gate i < n → P.loss ⊤ (pos + sp.gate i) < D)
    (hfee : ∀ i, pos + sp.gate i < n → (P.loss ⊤ (pos + sp.gate i) : ℝ) ≤ sp.B)
    (hxp : ∀ a, xp a ∈ s.val ∧ 0 < xp a ∧ xp a ≤ M)
    (hyq : ∀ b, yq b ∈ s.val ∧ 0 < yq b ∧ yq b ≤ M)
    (hsmall₁ : ∀ U, U.card < D → setMass p.w p.x U ≤ sp.C * ((U.card : ℝ) + sp.s₀) / sp.Wold)
    (hsmall₂ : ∀ U, U.card < D → setMass q.w q.x U ≤ sp.C * ((U.card : ℝ) + sp.s₀) / sp.Wold)
    (hcap : ∀ z, OriginalOuter.atom (p.combine q).w (p.combine q).x z ≤ sp.cap)
    (hprob : sp.ProbOk M) :
    ∃ (s' : Reach P (pos + sp.cut)) (r : RetainedLevel (p.combine q)),
      s.val ⊆ s'.val ∧
      r.S.card = sp.quota ∧
      r.T ≤ 2 * sp.quota ∧
      r.eps ≤ sp.ε ∧
      r.δ = sp.δ ∧
      r.s = sp.s_cut ∧
      r.η = sp.η_freq ∧
      (∃ x_out : r.out.A → ℕ,
        (∀ a, r.out.x a = (x_out a : ℤ)) ∧
        (∀ a, x_out a ∈ s'.val ∧ 0 < x_out a ∧ x_out a ≤ 2 * M)) ∧
      (D ≤ (s'.val.filter fun a => M ≤ a).card) ∧
      (∀ b, sp.b₀ ≤ b → b ≤ sp.bmax →
        ¬ ∃ J : Finset (Fin r.T), J.card = 16 * b ∧ (J.image r.sample).card ≤ b) ∧
      (∀ z : ℤ,
        OriginalOuter.atom (prodWeight (prefixWeight : Fin r.T → ℝ) prefixWeight)
          (fun ab => r.sample ab.1 + r.sample ab.2) z ≤
          sp.cap + (2 * sp.Δ_pair r.T + (sp.b_mult : ℝ)) / (r.T : ℝ) ^ 2) := by
  let V := Icc (0 : ℤ) (4 * (M : ℤ))
  obtain ⟨act, r, hcard, hT, heps, hδ, hs_cut, hη, hxout, hM', hsample_range, hocc, hpairV⟩ :=
    adaptive_step_exists valid s sp.gate sp.hg sp.N sp.cut sp.quota hcut sp.hgate sp.hquota
      sp.hN sp.h2qN p q xp yq hxp_eq hyq_eq D M hM hcost hxp hyq
      sp.C sp.Wold sp.s₀ sp.hC sp.hWold sp.hs₀ hsmall₁ hsmall₂ sp.B hfee
      sp.α sp.ε sp.Δw sp.Δr sp.hα0 sp.hα1 sp.hα sp.hε0 sp.hε1 sp.hΔw sp.hΔr sp.hcrude
      sp.cap sp.hcap0 hcap sp.b₀ sp.bmax sp.b_mult V sp.δ sp.s_cut sp.η_freq
      sp.hδ sp.hs_cut sp.hη_freq sp.Δ_pair sp.hΔ_pair hprob
  refine ⟨replayPrefix valid s act sp.cut hcut, r, replayPrefix_subset valid s act sp.cut hcut,
    hcard, hT, heps, hδ, hs_cut, hη, hxout, hM', hocc, ?_⟩
  intro z
  by_cases hz : z ∈ V
  · exact hpairV z hz
  · have hzero : OriginalOuter.atom (prodWeight (prefixWeight : Fin r.T → ℝ) prefixWeight)
        (fun ab => r.sample ab.1 + r.sample ab.2) z = 0 := by
      apply atom_eq_zero_of_not_mem _ _ V _ hz
      intro ab
      have h1 := hsample_range ab.1
      have h2 := hsample_range ab.2
      exact mem_Icc.2 ⟨by linarith, by linarith⟩
    rw [hzero]
    have hT_pos : 0 < r.T := by
      have := r.pos
      have := r.length_eq
      omega
    have hΔ_nonneg : 0 ≤ sp.Δ_pair r.T := by
      apply sp.hΔ_pair
      refine mem_Icc.2 ⟨?_, hT⟩
      have := r.length_eq
      omega
    have hcap0 := sp.hcap0
    positivity

/-- Exact row count of a `SumTrace` of depth `d`. -/
lemma SumTrace.rows_length {p q : Law} {d : ℕ} (st : SumTrace p d q) (h : ℕ) :
    (st.tree.rows h).length = d := by
  induction st generalizing h with
  | zero => rfl
  | next prev step ih =>
    simp [SumTrace.tree, RollingTree.rows, ih]

/-- Exact row count of a `PreparationTrace` over `g` preparations. -/
lemma PreparationTrace.rows_length {P : ℕ → Law} {d : ℕ → ℕ} {g : ℕ} {p : Law}
    (tr : PreparationTrace P d g p) (h : ℕ) :
    (tr.tree.rows h).length = (∑ i ∈ indices g, d i) + (g - 1) := by
  induction tr with
  | first cur =>
    have h1 : indices 1 = {1} := by ext i; simp [indices]
    simp [PreparationTrace.tree, cur.rows_length, h1]
  | @next i old cur prev now merge ih =>
    have hpos := prev.pos
    have hI : indices (i + 1) = insert (i + 1) (indices i) := by
      ext j; simp [indices]; omega
    have hnot : i + 1 ∉ indices i := by simp [indices]
    simp only [PreparationTrace.tree, RollingTree.rows, List.length_cons, List.length_append,
      now.rows_length, ih, hI, sum_insert hnot]
    omega

/-- Deterministic route cursor after `j` repeated-sum levels (each consisting of an adaptive window
`cut k` followed by a single sparse warm-up block `warm k`). -/
def sumPos (pos₀ : ℕ) (cut warm : ℕ → ℕ) : ℕ → ℕ
  | 0 => pos₀
  | j + 1 => sumPos pos₀ cut warm j + cut j + warm j

/-- Finite induction constructing a full `SumTrace p₀ d p_d` of depth `d` on route `P`,
propagating pivot support in `s_d.val ∩ (0, 2^d * M₀]`, the `D`-th threshold `2^d * M₀`,
small-set mass, self-convolution cap `2 * 1.01^d / (L_i * K)`, and per-row Fourier bounds. -/
theorem sum_trace_exists {K : Type} [Field K] [CharZero K]
    {P : Route K} {n bound pos₀ D M₀ : ℕ} (valid : P.Valid bound n) (s₀ : Reach P pos₀)
    (d : ℕ) (p₀ : Law) (x₀ : p₀.A → ℕ)
    (hx₀_eq : ∀ a, p₀.x a = (x₀ a : ℤ))
    (hx₀ : ∀ a, x₀ a ∈ s₀.val ∧ 0 < x₀ a ∧ x₀ a ≤ M₀)
    (hM₀ : D ≤ (s₀.val.filter fun a => M₀ ≤ a).card)
    (sp : ℕ → LevelSpec P n D) (warm : ℕ → ℕ)
    (n_real L_i K_real eps_max : ℝ) (hn_real : 256 ≤ n_real) (hLi : 0 < L_i) (hKr : 0 < K_real)
    (hpos_end : sumPos pos₀ (fun j => (sp j).cut) warm d ≤ n)
    -- Per-level route gate, warm-up, parameter, and probability budgets
    (hcost : ∀ j < d, ∀ i, sumPos pos₀ (fun k => (sp k).cut) warm j + (sp j).gate i < n →
      P.loss ⊤ (sumPos pos₀ (fun k => (sp k).cut) warm j + (sp j).gate i) < D)
    (hfee : ∀ j < d, ∀ i, sumPos pos₀ (fun k => (sp k).cut) warm j + (sp j).gate i < n →
      (P.loss ⊤ (sumPos pos₀ (fun k => (sp k).cut) warm j + (sp j).gate i) : ℝ) ≤ (sp j).B)
    (hwarm : ∀ j < d, ∃ G : Finset ℕ,
      (∀ i < warm j, i ∈ G →
        P.loss ⊤ (sumPos pos₀ (fun k => (sp k).cut) warm j + (sp j).cut + i) < D) ∧
      D ≤ ((range (warm j)).filter fun i => i ∈ G).card)
    (hprob : ∀ j < d, (sp j).ProbOk (2 ^ j * M₀))
    -- Small-set and self-convolution handoff across levels
    (hsmall₀ : ∀ U, U.card < D →
      setMass p₀.w p₀.x U ≤ (sp 0).C * ((U.card : ℝ) + (sp 0).s₀) / (sp 0).Wold)
    (hcap₀ : ∀ z, OriginalOuter.atom (p₀.combine p₀).w (p₀.combine p₀).x z ≤
      2 / (L_i * K_real))
    (hcap_eq : ∀ j < d, (sp j).cap = 2 * (1.01 : ℝ) ^ j / (L_i * K_real))
    (hpair_slack : ∀ j < d, ∀ T ∈ Icc (sp j).quota (2 * (sp j).quota),
      (2 * (sp j).Δ_pair T + ((sp j).b_mult : ℝ)) / (T : ℝ) ^ 2 ≤ 0.003 / (L_i * K_real))
    (hsmall_next : ∀ j, j + 1 < d →
      ∀ U : Finset ℤ, U.card < D →
        16 * ((U.card : ℝ) + ((sp j).b₀ : ℝ)) / ((sp j).quota : ℝ) ≤
          (sp (j + 1)).C * ((U.card : ℝ) + (sp (j + 1)).s₀) / (sp (j + 1)).Wold)
    (hb_range : ∀ j < d, (sp j).b₀ ≤ (sp j).bmax ∧ ∀ U : Finset ℤ, U.card < D → U.card ≤ (sp j).bmax)
    -- Per-level Fourier row parameter specifications
    (heps_le : ∀ j < d, (sp j).ε ≤ 0.0001 ∧ (sp j).ε ≤ eps_max)
    (hfreq_spec : ∀ j < d,
      (sp j).δ = n_real ^ (-9 / 20 : ℝ) ∧
      (sp j).s_cut = n_real ^ (-1 / 4 : ℝ) ∧
      (sp j).η_freq ≤ n_real ^ (-12 : ℝ)) :
    ∃ (s_d : Reach P (sumPos pos₀ (fun k => (sp k).cut) warm d))
      (p_d : Law) (st : SumTrace p₀ d p_d),
      s₀.val ⊆ s_d.val ∧
      (∃ x_d : p_d.A → ℕ,
        (∀ a, p_d.x a = (x_d a : ℤ)) ∧
        (∀ a, x_d a ∈ s_d.val ∧ 0 < x_d a ∧ x_d a ≤ 2 ^ d * M₀)) ∧
      (D ≤ (s_d.val.filter fun a => 2 ^ d * M₀ ≤ a).card) ∧
      (∀ U : Finset ℤ, U.card < D →
        setMass p_d.w p_d.x U ≤
          if d = 0 then (sp 0).C * ((U.card : ℝ) + (sp 0).s₀) / (sp 0).Wold
          else 16 * ((U.card : ℝ) + ((sp (d - 1)).b₀ : ℝ)) / ((sp (d - 1)).quota : ℝ)) ∧
      (∀ z : ℤ, OriginalOuter.atom (p_d.combine p_d).w (p_d.combine p_d).x z ≤
        2 * (1.01 : ℝ) ^ d / (L_i * K_real)) ∧
      (∀ h : ℕ, 96 ≤ 2 * h → ∀ row ∈ st.tree.rows h,
        row.err ≤ 2 * n_real ^ (-12 : ℝ) ∧
        row.rel = n_real ^ (-1 / 5 : ℝ) ∧
        row.eps ≤ eps_max) := by
  induction d with
  | zero =>
    refine ⟨s₀, p₀, .zero, Subset.rfl, ⟨x₀, hx₀_eq, ?_⟩, ?_, ?_, ?_, ?_⟩
    · intro a; simpa using hx₀ a
    · simpa using hM₀
    · intro U hU; simpa using hsmall₀ U hU
    · intro z; simpa using hcap₀ z
    · intro h _ row hrow; simp [SumTrace.tree, RollingTree.rows] at hrow
  | succ d ih =>
    have hpos_d : sumPos pos₀ (fun k => (sp k).cut) warm d ≤ n := by
      simp only [sumPos] at hpos_end; omega
    obtain ⟨s_d, p_d, st_d, hsub_d, ⟨x_d, hxd_eq, hxd⟩, hM_d, hsmall_d, hcap_d, hrows_d⟩ :=
      ih hpos_d
        (fun j hj => hcost j (by omega))
        (fun j hj => hfee j (by omega))
        (fun j hj => hwarm j (by omega))
        (fun j hj => hprob j (by omega))
        (fun j hj => hcap_eq j (by omega))
        (fun j hj => hpair_slack j (by omega))
        (fun j hj => hsmall_next j (by omega))
        (fun j hj => hb_range j (by omega))
        (fun j hj => heps_le j (by omega))
        (fun j hj => hfreq_spec j (by omega))
    have hcut_d : sumPos pos₀ (fun k => (sp k).cut) warm d + (sp d).cut ≤ n := by
      simp only [sumPos] at hpos_end; omega
    have hsmall_for_d : ∀ U : Finset ℤ, U.card < D →
        setMass p_d.w p_d.x U ≤ (sp d).C * ((U.card : ℝ) + (sp d).s₀) / (sp d).Wold := by
      intro U hU
      have hsd := hsmall_d U hU
      by_cases hd0 : d = 0
      · subst hd0; simpa using hsd
      · simp only [hd0, ↓reduceIte] at hsd
        have hstep := hsmall_next (d - 1) (by omega) U hU
        rw [show d - 1 + 1 = d by omega] at hstep
        exact hsd.trans hstep
    have hcap_for_d : ∀ z : ℤ,
        OriginalOuter.atom (p_d.combine p_d).w (p_d.combine p_d).x z ≤ (sp d).cap := by
      intro z
      rw [hcap_eq d (Nat.lt_succ_self d)]
      exact hcap_d z
    obtain ⟨s_mid, r, hsub_mid, hcard_r, hT_r, heps_r, hδ_r, hs_r, hη_r,
      ⟨x_out, hxout_eq, hxout⟩, hM_mid, hocc_r, hpair_r⟩ :=
      adaptive_level_step valid s_d (sp d) hcut_d p_d p_d x_d x_d hxd_eq hxd_eq
        hM_d (hcost d (Nat.lt_succ_self d)) (hfee d (Nat.lt_succ_self d))
        hxd hxd hsmall_for_d hsmall_for_d hcap_for_d (hprob d (Nat.lt_succ_self d))
    have hwarm_bound : (sumPos pos₀ (fun k => (sp k).cut) warm d + (sp d).cut) + 1 * warm d ≤ n := by
      simp only [sumPos, one_mul] at hpos_end ⊢; exact hpos_end
    obtain ⟨s_next, hsub_warm, hM_next⟩ :=
      actual_warmup_blocks valid s_mid D (2 ^ d * M₀) 1 (warm d) hwarm_bound
        (fun j hj => by
          have hj0 : j = 0 := by omega
          subst hj0
          simpa using hwarm d (Nat.lt_succ_self d))
        hM_mid
    have hpos_eq : (sumPos pos₀ (fun k => (sp k).cut) warm d + (sp d).cut) + 1 * warm d =
        sumPos pos₀ (fun k => (sp k).cut) warm (d + 1) := by
      simp [sumPos]
    let s_final : Reach P (sumPos pos₀ (fun k => (sp k).cut) warm (d + 1)) := hpos_eq ▸ s_next
    have hs_final_val : s_final.val = s_next.val := by
      exact reach_cast_val hpos_eq s_next
    have h2pow : 2 * (2 ^ d * M₀) = 2 ^ (d + 1) * M₀ := by rw [pow_succ]; ring
    refine ⟨s_final, r.out, .next st_d r, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hs_final_val]; exact (hsub_d.trans hsub_mid).trans hsub_warm
    · refine ⟨x_out, hxout_eq, ?_⟩
      intro a
      rw [hs_final_val, ← h2pow]
      exact ⟨hsub_warm (hxout a).1, (hxout a).2.1, (hxout a).2.2⟩
    · rw [hs_final_val, ← h2pow]
      simpa using hM_next
    · intro U hU
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [retained_out_set_mass]
      have hbr := hb_range d (Nat.lt_succ_self d)
      have hmass := all_small_sets_retained r.S r.pos r.sample (sp d).b₀ (sp d).bmax
        hbr.1 hocc_r U (hbr.2 U hU)
      simpa [hcard_r] using hmass
    · intro z
      have hB : 2 ≤ 2 * (1.01 : ℝ) ^ d := by
        have : 1 ≤ (1.01 : ℝ) ^ d := one_le_pow₀ (by norm_num)
        linarith
      have hT_mem : r.T ∈ Icc (sp d).quota (2 * (sp d).quota) := by
        refine mem_Icc.2 ⟨?_, hT_r⟩
        have := r.length_eq
        omega
      have hprefix : ∀ w : ℤ,
          OriginalOuter.atom (prodWeight (prefixWeight : Fin r.T → ℝ) prefixWeight)
            (fun ab => r.sample ab.1 + r.sample ab.2) w ≤
            (2 * (1.01 : ℝ) ^ d + 0.003) / (L_i * K_real) := by
        intro w
        have hp := hpair_r w
        rw [hcap_eq d (Nat.lt_succ_self d)] at hp
        have hsl := hpair_slack d (Nat.lt_succ_self d) r.T hT_mem
        linarith [show (2 * (1.01 : ℝ) ^ d + 0.003) / (L_i * K_real) =
          2 * (1.01 : ℝ) ^ d / (L_i * K_real) + 0.003 / (L_i * K_real) by ring]
      have hself := retained_out_selfconv_bound r (2 * (1.01 : ℝ) ^ d) (L_i * K_real)
        hB (mul_pos hLi hKr) (heps_r.trans (heps_le d (Nat.lt_succ_self d)).1) hprefix z
      have hpow : 1.01 * (2 * (1.01 : ℝ) ^ d) = 2 * (1.01 : ℝ) ^ (d + 1) := by
        rw [pow_succ]; ring
      rwa [hpow] at hself
    · intro h hh row hrow
      simp only [SumTrace.tree, RollingTree.rows, List.mem_cons] at hrow
      rcases hrow with rfl | hrow_prev
      · have hfs := hfreq_spec d (Nat.lt_succ_self d)
        have hrf := r.row_frequency h n_real hn_real hh
          (hδ_r.trans hfs.1) (hs_r.trans hfs.2.1) (hη_r ▸ hfs.2.2)
        exact ⟨hrf.2, hrf.1, heps_r.trans (heps_le d (Nat.lt_succ_self d)).2⟩
      · exact hrows_d (2 * h) (by omega) row hrow_prev

/-- Deterministic route cursor after `g` preparations (`g ≥ 1`). -/
def prepPos (pos₀ : ℕ) (d : ℕ → ℕ) (sumCut sumWarm : ℕ → ℕ → ℕ) (mergeCut mergeWarm : ℕ → ℕ) : ℕ → ℕ
  | 0 => pos₀
  | 1 => sumPos pos₀ (sumCut 1) (sumWarm 1) (d 1)
  | i + 2 =>
    sumPos (prepPos pos₀ d sumCut sumWarm mergeCut mergeWarm (i + 1))
      (sumCut (i + 2)) (sumWarm (i + 2)) (d (i + 2)) +
      mergeCut (i + 2) + mergeWarm (i + 2)

/-- Deterministic pivot scale threshold after `g` preparations (`g ≥ 1`). -/
def prepScale (M₀ : ℕ) (d : ℕ → ℕ) : ℕ → ℕ
  | 0 => M₀
  | 1 => 2 ^ (d 1) * M₀
  | i + 2 => 2 * (2 ^ (d (i + 2)) * prepScale M₀ d (i + 1))

lemma le_prepScale (M₀ : ℕ) (d : ℕ → ℕ) (g : ℕ) : M₀ ≤ prepScale M₀ d g := by
  induction g with
  | zero => exact le_rfl
  | succ g ih =>
    cases g with
    | zero =>
      simp only [prepScale]
      exact Nat.le_mul_of_pos_left M₀ (by positivity)
    | succ g =>
      simp only [prepScale]
      have h1 : 1 ≤ 2 ^ (d (g + 2)) := Nat.one_le_pow _ _ (by decide)
      nlinarith

/-- Bundled per-preparation adaptive schedule across all `g` preparations. -/
structure PrepSchedule {K : Type} [Field K] [CharZero K] (P : Route K) (n D : ℕ)
    (d : ℕ → ℕ) where
  pos₀ : ℕ
  sumSpec : ℕ → ℕ → LevelSpec P n D
  sumWarm : ℕ → ℕ → ℕ
  mergeSpec : ℕ → LevelSpec P n D
  mergeWarm : ℕ → ℕ

def PrepSchedule.pos {K : Type} [Field K] [CharZero K] {P : Route K} {n D : ℕ} {d : ℕ → ℕ}
    (sc : PrepSchedule P n D d) (i : ℕ) : ℕ :=
  prepPos sc.pos₀ d (fun p j => (sc.sumSpec p j).cut) sc.sumWarm
    (fun p => (sc.mergeSpec p).cut) sc.mergeWarm i

/-- Full sequential existential construction of a `PreparationTrace (originalMixtures G) d g r_final.out`
on route `P` for any `g ≥ 1` (with `1 ≤ d 1` when `g = 1`), constructing the final reachable state
`s_final`, the terminal `RetainedLevel`, and proving all support, empirical, and Fourier row bounds. -/
theorem preparation_trace_exists {K : Type} [Field K] [CharZero K]
    {P : Route K} {n bound D M₀ g : ℕ} (valid : P.Valid bound n)
    (d : ℕ → ℕ) (sc : PrepSchedule P n D d) (s₀ : Reach P sc.pos₀)
    (G : ℕ → Finset ℕ) (L : ℕ → ℝ) (n_real K_real eps_max : ℝ)
    (hg : 1 ≤ g) (hd1 : 1 ≤ d 1) (hD2 : 2 ≤ D)
    (hn_real : 256 ≤ n_real) (hKr : 0 < K_real)
    (hL_pos : ∀ i ∈ Icc 1 g, 0 < L i)
    (hG : ∀ i ∈ indices g, 0 < (G i).card)
    (hG_sub : ∀ i ∈ indices g, G i ⊆ s₀.val)
    (hG_pos : ∀ z ∈ sourceUnionOne g G, 0 < z ∧ z ≤ M₀)
    (hM₀ : D ≤ (s₀.val.filter fun a => M₀ ≤ a).card)
    (hpos_end : sc.pos g ≤ n)
    -- Per-preparation sum-level gate, warm-up, parameter, and probability hypotheses
    (hsum_cost : ∀ p ∈ Icc 1 g, ∀ j < d p, ∀ i,
      sumPos (sc.pos (p - 1)) (fun k => (sc.sumSpec p k).cut) (sc.sumWarm p) j +
        (sc.sumSpec p j).gate i < n →
      P.loss ⊤ (sumPos (sc.pos (p - 1)) (fun k => (sc.sumSpec p k).cut) (sc.sumWarm p) j +
        (sc.sumSpec p j).gate i) < D)
    (hsum_fee : ∀ p ∈ Icc 1 g, ∀ j < d p, ∀ i,
      sumPos (sc.pos (p - 1)) (fun k => (sc.sumSpec p k).cut) (sc.sumWarm p) j +
        (sc.sumSpec p j).gate i < n →
      (P.loss ⊤ (sumPos (sc.pos (p - 1)) (fun k => (sc.sumSpec p k).cut) (sc.sumWarm p) j +
        (sc.sumSpec p j).gate i) : ℝ) ≤ (sc.sumSpec p j).B)
    (hsum_warm : ∀ p ∈ Icc 1 g, ∀ j < d p, ∃ Gw : Finset ℕ,
      (∀ i < sc.sumWarm p j, i ∈ Gw →
        P.loss ⊤ (sumPos (sc.pos (p - 1)) (fun k => (sc.sumSpec p k).cut) (sc.sumWarm p) j +
          (sc.sumSpec p j).cut + i) < D) ∧
      D ≤ ((range (sc.sumWarm p j)).filter fun i => i ∈ Gw).card)
    (hsum_prob : ∀ p ∈ Icc 1 g, ∀ j < d p,
      (sc.sumSpec p j).ProbOk (2 ^ j * prepScale M₀ d (p - 1)))
    (hsum_small0 : ∀ p ∈ Icc 1 g, ∀ U : Finset ℤ, U.card < D →
      ((U.card : ℝ) / ((G p).card : ℝ) + (U.card : ℝ) / ((G 1).card : ℝ)) / 2 ≤
        (sc.sumSpec p 0).C * ((U.card : ℝ) + (sc.sumSpec p 0).s₀) / (sc.sumSpec p 0).Wold)
    (hsum_cap0 : ∀ p ∈ Icc 1 g,
      (1 / ((G p).card : ℝ) + 1 / ((G 1).card : ℝ)) / 2 ≤ 2 / (L p * K_real))
    (hsum_cap_eq : ∀ p ∈ Icc 1 g, ∀ j < d p,
      (sc.sumSpec p j).cap = 2 * (1.01 : ℝ) ^ j / (L p * K_real))
    (hsum_pair_slack : ∀ p ∈ Icc 1 g, ∀ j < d p,
      ∀ T ∈ Icc (sc.sumSpec p j).quota (2 * (sc.sumSpec p j).quota),
      (2 * (sc.sumSpec p j).Δ_pair T + ((sc.sumSpec p j).b_mult : ℝ)) / (T : ℝ) ^ 2 ≤
        0.003 / (L p * K_real))
    (hsum_small_next : ∀ p ∈ Icc 1 g, ∀ j, j + 1 < d p → ∀ U : Finset ℤ, U.card < D →
      16 * ((U.card : ℝ) + ((sc.sumSpec p j).b₀ : ℝ)) / ((sc.sumSpec p j).quota : ℝ) ≤
        (sc.sumSpec p (j + 1)).C * ((U.card : ℝ) + (sc.sumSpec p (j + 1)).s₀) /
          (sc.sumSpec p (j + 1)).Wold)
    (hsum_b : ∀ p ∈ Icc 1 g, ∀ j < d p,
      (sc.sumSpec p j).b₀ ≤ (sc.sumSpec p j).bmax ∧
      ∀ U : Finset ℤ, U.card < D → U.card ≤ (sc.sumSpec p j).bmax)
    (hsum_eps : ∀ p ∈ Icc 1 g, ∀ j < d p,
      (sc.sumSpec p j).ε ≤ 0.0001 ∧ (sc.sumSpec p j).ε ≤ eps_max)
    (hsum_freq : ∀ p ∈ Icc 1 g, ∀ j < d p,
      (sc.sumSpec p j).δ = n_real ^ (-9 / 20 : ℝ) ∧
      (sc.sumSpec p j).s_cut = n_real ^ (-1 / 4 : ℝ) ∧
      (sc.sumSpec p j).η_freq ≤ n_real ^ (-12 : ℝ))
    -- Per-preparation merge-level gate, warm-up, parameter, and probability hypotheses (p ≥ 2)
    (hmerge_cost : ∀ p ∈ Icc 2 g, ∀ i,
      sumPos (sc.pos (p - 1)) (fun k => (sc.sumSpec p k).cut) (sc.sumWarm p) (d p) +
        (sc.mergeSpec p).gate i < n →
      P.loss ⊤ (sumPos (sc.pos (p - 1)) (fun k => (sc.sumSpec p k).cut) (sc.sumWarm p) (d p) +
        (sc.mergeSpec p).gate i) < D)
    (hmerge_fee : ∀ p ∈ Icc 2 g, ∀ i,
      sumPos (sc.pos (p - 1)) (fun k => (sc.sumSpec p k).cut) (sc.sumWarm p) (d p) +
        (sc.mergeSpec p).gate i < n →
      (P.loss ⊤ (sumPos (sc.pos (p - 1)) (fun k => (sc.sumSpec p k).cut) (sc.sumWarm p) (d p) +
        (sc.mergeSpec p).gate i) : ℝ) ≤ (sc.mergeSpec p).B)
    (hmerge_warm : ∀ p ∈ Icc 2 g, ∃ Gw : Finset ℕ,
      (∀ i < sc.mergeWarm p, i ∈ Gw →
        P.loss ⊤ (sumPos (sc.pos (p - 1)) (fun k => (sc.sumSpec p k).cut) (sc.sumWarm p) (d p) +
          (sc.mergeSpec p).cut + i) < D) ∧
      D ≤ ((range (sc.mergeWarm p)).filter fun i => i ∈ Gw).card)
    (hmerge_prob : ∀ p ∈ Icc 2 g,
      (sc.mergeSpec p).ProbOk (2 ^ (d p) * prepScale M₀ d (p - 1)))
    (hmerge_small_cur : ∀ p ∈ Icc 2 g, ∀ U : Finset ℤ, U.card < D →
      (if d p = 0 then (sc.sumSpec p 0).C * ((U.card : ℝ) + (sc.sumSpec p 0).s₀) / (sc.sumSpec p 0).Wold
       else 16 * ((U.card : ℝ) + ((sc.sumSpec p (d p - 1)).b₀ : ℝ)) / ((sc.sumSpec p (d p - 1)).quota : ℝ)) ≤
        (sc.mergeSpec p).C * ((U.card : ℝ) + (sc.mergeSpec p).s₀) / (sc.mergeSpec p).Wold)
    (hmerge_small_old : ∀ p ∈ Icc 2 g, ∀ U : Finset ℤ, U.card < D →
      (if p = 2 then
          16 * ((U.card : ℝ) + ((sc.sumSpec 1 (d 1 - 1)).b₀ : ℝ)) / ((sc.sumSpec 1 (d 1 - 1)).quota : ℝ)
       else
          16 * ((U.card : ℝ) + ((sc.mergeSpec (p - 1)).b₀ : ℝ)) / ((sc.mergeSpec (p - 1)).quota : ℝ)) ≤
        (sc.mergeSpec p).C * ((U.card : ℝ) + (sc.mergeSpec p).s₀) / (sc.mergeSpec p).Wold)
    (hmerge_cap : ∀ p ∈ Icc 2 g,
      (sc.mergeSpec p).C * (1 + (sc.mergeSpec p).s₀) / (sc.mergeSpec p).Wold ≤ (sc.mergeSpec p).cap)
    (hmerge_b : ∀ p ∈ Icc 2 g,
      (sc.mergeSpec p).b₀ ≤ (sc.mergeSpec p).bmax ∧
      ∀ U : Finset ℤ, U.card < D → U.card ≤ (sc.mergeSpec p).bmax)
    (hmerge_eps : ∀ p ∈ Icc 2 g, (sc.mergeSpec p).ε ≤ 0.0001 ∧ (sc.mergeSpec p).ε ≤ eps_max)
    (hmerge_freq : ∀ p ∈ Icc 2 g,
      (sc.mergeSpec p).δ = n_real ^ (-9 / 20 : ℝ) ∧
      (sc.mergeSpec p).s_cut = n_real ^ (-1 / 4 : ℝ) ∧
      (sc.mergeSpec p).η_freq ≤ n_real ^ (-12 : ℝ)) :
    ∃ (s_g : Reach P (sc.pos g)) (M_final : Law) (r_final : RetainedLevel M_final)
      (trace : PreparationTrace (originalMixtures G) d g r_final.out),
      let sp_final := if g = 1 then sc.sumSpec 1 (d 1 - 1) else sc.mergeSpec g
      s₀.val ⊆ s_g.val ∧
      r_final.S.card = sp_final.quota ∧
      r_final.T ≤ 2 * sp_final.quota ∧
      r_final.eps ≤ sp_final.ε ∧
      (∃ x_out : r_final.out.A → ℕ,
        (∀ a, r_final.out.x a = (x_out a : ℤ)) ∧
        (∀ a, x_out a ∈ s_g.val ∧ 0 < x_out a ∧ x_out a ≤ prepScale M₀ d g)) ∧
      (D ≤ (s_g.val.filter fun a => prepScale M₀ d g ≤ a).card) ∧
      (∀ U : Finset ℤ, U.card < D →
        setMass r_final.out.w r_final.out.x U ≤
          16 * ((U.card : ℝ) + (sp_final.b₀ : ℝ)) / (sp_final.quota : ℝ)) ∧
      (∀ b, sp_final.b₀ ≤ b → b ≤ sp_final.bmax →
        ¬ ∃ J : Finset (Fin r_final.T), J.card = 16 * b ∧ (J.image r_final.sample).card ≤ b) ∧
      (∀ z : ℤ,
        OriginalOuter.atom (prodWeight (prefixWeight : Fin r_final.T → ℝ) prefixWeight)
          (fun ab => r_final.sample ab.1 + r_final.sample ab.2) z ≤
          sp_final.cap + (2 * sp_final.Δ_pair r_final.T + (sp_final.b_mult : ℝ)) / (r_final.T : ℝ) ^ 2) ∧
      (∀ h : ℕ, 96 ≤ 2 * h → ∀ row ∈ trace.tree.rows h,
        row.err ≤ 2 * n_real ^ (-12 : ℝ) ∧
        row.rel = n_real ^ (-1 / 5 : ℝ) ∧
        row.eps ≤ eps_max) := by
  induction g with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      -- Base case: g = 1. Write d 1 = d0 + 1 and run sum_trace_exists for d0 + 1 adaptive step.
      obtain ⟨d0, hd1_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d 1 ≠ 0)
      have h1_mem : (1 : ℕ) ∈ Icc 1 1 := mem_Icc.2 ⟨le_rfl, le_rfl⟩
      have h1_idx : (1 : ℕ) ∈ indices 1 := mem_Icc.2 ⟨le_rfl, le_rfl⟩
      have hG1 := hG 1 h1_idx
      have hG1_sub := hG_sub 1 h1_idx
      have hG1_pos : ∀ z ∈ G 1, 0 < z ∧ z ≤ M₀ := by
        intro z hz
        exact hG_pos z (Finset.mem_biUnion.2 ⟨1, h1_idx, hz⟩)
      obtain ⟨⟨x₀, hx₀_eq, hx₀⟩, hmix_small⟩ :=
        originalMixtures_props G 1 s₀.val M₀ hG1 hG1 hG1_sub hG1_sub hG1_pos hG1_pos
      have hsmall0 : ∀ U : Finset ℤ, U.card < D →
          setMass (originalMixtures G 1).w (originalMixtures G 1).x U ≤
            (sc.sumSpec 1 0).C * ((U.card : ℝ) + (sc.sumSpec 1 0).s₀) / (sc.sumSpec 1 0).Wold :=
        fun U hU => (hmix_small U).trans (hsum_small0 1 h1_mem U hU)
      have hcap0 : ∀ z : ℤ,
          OriginalOuter.atom ((originalMixtures G 1).combine (originalMixtures G 1)).w
            ((originalMixtures G 1).combine (originalMixtures G 1)).x z ≤ 2 / (L 1 * K_real) := by
        intro z
        refine (atom_combine_le_of_singleton _ _
          ((1 / ((G 1).card : ℝ) + 1 / ((G 1).card : ℝ)) / 2)
          (fun y => by simpa using hmix_small {y}) z).trans ?_
        exact hsum_cap0 1 h1_mem
      have hpos_d0 : sumPos sc.pos₀ (fun k => (sc.sumSpec 1 k).cut) (sc.sumWarm 1) d0 ≤ n := by
        have hp1 : sc.pos 1 = sumPos sc.pos₀ (fun k => (sc.sumSpec 1 k).cut) (sc.sumWarm 1) (d0 + 1) := by
          simp [PrepSchedule.pos, prepPos, hd1_eq]
        rw [hp1, sumPos] at hpos_end
        omega
      have hsc0 : sc.pos 0 = sc.pos₀ := rfl
      have hsc0_scale : prepScale M₀ d 0 = M₀ := rfl
      obtain ⟨s_d0, p_d0, st_d0, hsub_d0, ⟨x_d0, hxd0_eq, hxd0⟩, hM_d0, hsmall_d0, hcap_d0, hrows_d0⟩ :=
        sum_trace_exists valid s₀ d0 (originalMixtures G 1) x₀ hx₀_eq hx₀ hM₀
          (sc.sumSpec 1) (sc.sumWarm 1) n_real (L 1) K_real eps_max hn_real (hL_pos 1 h1_mem) hKr
          hpos_d0
          (fun j hj => by simpa [hsc0] using hsum_cost 1 h1_mem j (by omega))
          (fun j hj => by simpa [hsc0] using hsum_fee 1 h1_mem j (by omega))
          (fun j hj => by simpa [hsc0] using hsum_warm 1 h1_mem j (by omega))
          (fun j hj => by simpa [hsc0_scale] using hsum_prob 1 h1_mem j (by omega))
          hsmall0 hcap0
          (fun j hj => hsum_cap_eq 1 h1_mem j (by omega))
          (fun j hj => hsum_pair_slack 1 h1_mem j (by omega))
          (fun j hj => hsum_small_next 1 h1_mem j (by omega))
          (fun j hj => hsum_b 1 h1_mem j (by omega))
          (fun j hj => hsum_eps 1 h1_mem j (by omega))
          (fun j hj => hsum_freq 1 h1_mem j (by omega))
      have hcut_d0 : sumPos sc.pos₀ (fun k => (sc.sumSpec 1 k).cut) (sc.sumWarm 1) d0 +
          (sc.sumSpec 1 d0).cut ≤ n := by
        have hp1 : sc.pos 1 = sumPos sc.pos₀ (fun k => (sc.sumSpec 1 k).cut) (sc.sumWarm 1) (d0 + 1) := by
          simp [PrepSchedule.pos, prepPos, hd1_eq]
        rw [hp1, sumPos] at hpos_end
        omega
      have hsmall_for_d0 : ∀ U : Finset ℤ, U.card < D →
          setMass p_d0.w p_d0.x U ≤
            (sc.sumSpec 1 d0).C * ((U.card : ℝ) + (sc.sumSpec 1 d0).s₀) / (sc.sumSpec 1 d0).Wold := by
        intro U hU
        have hsd := hsmall_d0 U hU
        by_cases h0 : d0 = 0
        · subst h0; simpa using hsd
        · simp only [h0, ↓reduceIte] at hsd
          have hstep := hsum_small_next 1 h1_mem (d0 - 1) (by omega) U hU
          rw [show d0 - 1 + 1 = d0 by omega] at hstep
          exact hsd.trans hstep
      have hcap_for_d0 : ∀ z : ℤ,
          OriginalOuter.atom (p_d0.combine p_d0).w (p_d0.combine p_d0).x z ≤ (sc.sumSpec 1 d0).cap := by
        intro z
        rw [hsum_cap_eq 1 h1_mem d0 (by omega)]
        exact hcap_d0 z
      obtain ⟨s_mid, r, hsub_mid, hcard_r, hT_r, heps_r, hδ_r, hs_r, hη_r,
        ⟨x_out, hxout_eq, hxout⟩, hM_mid, hocc_r, hpair_r⟩ :=
        adaptive_level_step valid s_d0 (sc.sumSpec 1 d0) hcut_d0 p_d0 p_d0 x_d0 x_d0 hxd0_eq hxd0_eq
          hM_d0
          (by simpa [hsc0] using hsum_cost 1 h1_mem d0 (by omega))
          (by simpa [hsc0] using hsum_fee 1 h1_mem d0 (by omega))
          hxd0 hxd0 hsmall_for_d0 hsmall_for_d0 hcap_for_d0
          (by simpa [hsc0_scale] using hsum_prob 1 h1_mem d0 (by omega))
      have hwarm_bound : (sumPos sc.pos₀ (fun k => (sc.sumSpec 1 k).cut) (sc.sumWarm 1) d0 +
          (sc.sumSpec 1 d0).cut) + 1 * sc.sumWarm 1 d0 ≤ n := by
        have hp1 : sc.pos 1 = sumPos sc.pos₀ (fun k => (sc.sumSpec 1 k).cut) (sc.sumWarm 1) (d0 + 1) := by
          simp [PrepSchedule.pos, prepPos, hd1_eq]
        rw [hp1, sumPos] at hpos_end
        omega
      obtain ⟨s_next, hsub_warm, hM_next⟩ :=
        actual_warmup_blocks valid s_mid D (2 ^ d0 * M₀) 1 (sc.sumWarm 1 d0) hwarm_bound
          (fun j hj => by
            have hj0 : j = 0 := by omega
            subst hj0
            simpa [hsc0] using hsum_warm 1 h1_mem d0 (by omega))
          hM_mid
      have hpos_eq : (sumPos sc.pos₀ (fun k => (sc.sumSpec 1 k).cut) (sc.sumWarm 1) d0 +
          (sc.sumSpec 1 d0).cut) + 1 * sc.sumWarm 1 d0 = sc.pos 1 := by
        simp [PrepSchedule.pos, prepPos, hd1_eq, sumPos]
      let s_final : Reach P (sc.pos 1) := hpos_eq ▸ s_next
      have hs_final_val : s_final.val = s_next.val := by
        exact reach_cast_val hpos_eq s_next
      have h2pow : 2 * (2 ^ d0 * M₀) = prepScale M₀ d 1 := by
        simp only [prepScale, hd1_eq, pow_succ]; ring
      have hcast_rows : ∀ {a b : ℕ} (h : a = b) (st : SumTrace (originalMixtures G 1) a r.out) (h0 : ℕ),
          (h ▸ st).tree.rows h0 = st.tree.rows h0 := by
        intro a b h st h0; subst h; rfl
      let st_full : SumTrace (originalMixtures G 1) (d 1) r.out :=
        hd1_eq.symm ▸ SumTrace.next st_d0 r
      have hrows_full : ∀ h, st_full.tree.rows h = (SumTrace.next st_d0 r).tree.rows h :=
        fun h => hcast_rows hd1_eq.symm (SumTrace.next st_d0 r) h
      refine ⟨s_final, p_d0.combine p_d0, r, .first st_full, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hs_final_val]; exact (hsub_d0.trans hsub_mid).trans hsub_warm
      · simpa [hd1_eq] using hcard_r
      · simpa [hd1_eq] using hT_r
      · simpa [hd1_eq] using heps_r
      · refine ⟨x_out, hxout_eq, ?_⟩
        intro a
        rw [hs_final_val, ← h2pow]
        exact ⟨hsub_warm (hxout a).1, (hxout a).2.1, (hxout a).2.2⟩
      · rw [hs_final_val, ← h2pow]
        simpa using hM_next
      · intro U hU
        simp only [↓reduceIte, hd1_eq]
        rw [retained_out_set_mass]
        have hbr := hsum_b 1 h1_mem d0 (by omega)
        have hmass := all_small_sets_retained r.S r.pos r.sample (sc.sumSpec 1 d0).b₀
          (sc.sumSpec 1 d0).bmax hbr.1 hocc_r U (hbr.2 U hU)
        simpa [hcard_r] using hmass
      · simpa [hd1_eq] using hocc_r
      · simpa [hd1_eq] using hpair_r
      · intro h hh row hrow
        simp only [PreparationTrace.tree, hrows_full, SumTrace.tree, RollingTree.rows,
          List.mem_cons] at hrow
        rcases hrow with rfl | hrow_prev
        · have hfs := hsum_freq 1 h1_mem d0 (by omega)
          have hrf := r.row_frequency h n_real hn_real hh
            (hδ_r.trans hfs.1) (hs_r.trans hfs.2.1) (hη_r ▸ hfs.2.2)
          exact ⟨hrf.2, hrf.1, heps_r.trans (hsum_eps 1 h1_mem d0 (by omega)).2⟩
        · exact hrows_d0 (2 * h) (by omega) row hrow_prev
    | succ m =>
      -- Inductive step: g = m + 2 = (m + 1) + 1
      let prev_g := m + 1
      let cur_g := m + 2
      have hprev_def : prev_g = m + 1 := rfl
      have hcur_def : cur_g = m + 1 + 1 := rfl
      have hpos_end' : sc.pos cur_g ≤ n := hpos_end
      have hcur_mem : cur_g ∈ Icc 1 cur_g := mem_Icc.2 ⟨by omega, le_rfl⟩
      have hcur_mem2 : cur_g ∈ Icc 2 cur_g := mem_Icc.2 ⟨by omega, le_rfl⟩
      have hcur_idx : cur_g ∈ indices cur_g := mem_Icc.2 ⟨by omega, le_rfl⟩
      have h1_idx : (1 : ℕ) ∈ indices cur_g := mem_Icc.2 ⟨le_rfl, by omega⟩
      have hsumPos_mono : ∀ p0 c w k, p0 ≤ sumPos p0 c w k := by
        intro p0 c w k
        induction k with
        | zero => exact le_rfl
        | succ k ihk => simp only [sumPos]; omega
      have hpos_prev : sc.pos prev_g ≤ n := by
        have hcur_eq : sc.pos cur_g =
            sumPos (sc.pos prev_g) (fun k => (sc.sumSpec cur_g k).cut) (sc.sumWarm cur_g) (d cur_g) +
              (sc.mergeSpec cur_g).cut + sc.mergeWarm cur_g := rfl
        have hle := hsumPos_mono (sc.pos prev_g) (fun k => (sc.sumSpec cur_g k).cut)
          (sc.sumWarm cur_g) (d cur_g)
        omega
      have hIcc1 : Icc 1 prev_g ⊆ Icc 1 cur_g := Icc_subset_Icc_right (by omega)
      have hIcc2 : Icc 2 prev_g ⊆ Icc 2 cur_g := Icc_subset_Icc_right (by omega)
      have hIdx : indices prev_g ⊆ indices cur_g := Icc_subset_Icc_right (by omega)
      have hsrc_sub : sourceUnionOne prev_g G ⊆ sourceUnionOne cur_g G := by
        intro z hz
        obtain ⟨i, hi, hzi⟩ := Finset.mem_biUnion.1 hz
        exact Finset.mem_biUnion.2 ⟨i, hIdx hi, hzi⟩
      obtain ⟨s_prev, M_prev, r_prev, tr_prev, hsub_prev, hcard_prev, _hT_prev, _heps_prev,
        ⟨x_prev, hxprev_eq, hxprev⟩, hM_prev, hsmall_prev, _hocc_prev, _hpair_prev, hrows_prev⟩ :=
        ih (by omega)
          (fun i hi => hL_pos i (hIcc1 hi))
          (fun i hi => hG i (hIdx hi))
          (fun i hi => hG_sub i (hIdx hi))
          (fun z hz => hG_pos z (hsrc_sub hz))
          hpos_prev
          (fun p hp => hsum_cost p (hIcc1 hp))
          (fun p hp => hsum_fee p (hIcc1 hp))
          (fun p hp => hsum_warm p (hIcc1 hp))
          (fun p hp => hsum_prob p (hIcc1 hp))
          (fun p hp => hsum_small0 p (hIcc1 hp))
          (fun p hp => hsum_cap0 p (hIcc1 hp))
          (fun p hp => hsum_cap_eq p (hIcc1 hp))
          (fun p hp => hsum_pair_slack p (hIcc1 hp))
          (fun p hp => hsum_small_next p (hIcc1 hp))
          (fun p hp => hsum_b p (hIcc1 hp))
          (fun p hp => hsum_eps p (hIcc1 hp))
          (fun p hp => hsum_freq p (hIcc1 hp))
          (fun p hp => hmerge_cost p (hIcc2 hp))
          (fun p hp => hmerge_fee p (hIcc2 hp))
          (fun p hp => hmerge_warm p (hIcc2 hp))
          (fun p hp => hmerge_prob p (hIcc2 hp))
          (fun p hp => hmerge_small_cur p (hIcc2 hp))
          (fun p hp => hmerge_small_old p (hIcc2 hp))
          (fun p hp => hmerge_cap p (hIcc2 hp))
          (fun p hp => hmerge_b p (hIcc2 hp))
          (fun p hp => hmerge_eps p (hIcc2 hp))
          (fun p hp => hmerge_freq p (hIcc2 hp))
      -- Run sum_trace_exists for preparation cur_g starting from s_prev at scale prepScale M₀ d prev_g
      have hM0_le : M₀ ≤ prepScale M₀ d prev_g := le_prepScale M₀ d prev_g
      have hGcur_sub : G cur_g ⊆ s_prev.val := (hG_sub cur_g hcur_idx).trans hsub_prev
      have hG1_sub : G 1 ⊆ s_prev.val := (hG_sub 1 h1_idx).trans hsub_prev
      have hGcur_pos : ∀ z ∈ G cur_g, 0 < z ∧ z ≤ prepScale M₀ d prev_g := by
        intro z hz
        have h := hG_pos z (Finset.mem_biUnion.2 ⟨cur_g, hcur_idx, hz⟩)
        exact ⟨h.1, h.2.trans hM0_le⟩
      have hG1_pos : ∀ z ∈ G 1, 0 < z ∧ z ≤ prepScale M₀ d prev_g := by
        intro z hz
        have h := hG_pos z (Finset.mem_biUnion.2 ⟨1, h1_idx, hz⟩)
        exact ⟨h.1, h.2.trans hM0_le⟩
      obtain ⟨⟨x_init, hxinit_eq, hxinit⟩, hmix_small⟩ :=
        originalMixtures_props G cur_g s_prev.val (prepScale M₀ d prev_g)
          (hG cur_g hcur_idx) (hG 1 h1_idx) hGcur_sub hG1_sub hGcur_pos hG1_pos
      have hsmall_init : ∀ U : Finset ℤ, U.card < D →
          setMass (originalMixtures G cur_g).w (originalMixtures G cur_g).x U ≤
            (sc.sumSpec cur_g 0).C * ((U.card : ℝ) + (sc.sumSpec cur_g 0).s₀) /
              (sc.sumSpec cur_g 0).Wold :=
        fun U hU => (hmix_small U).trans (hsum_small0 cur_g hcur_mem U hU)
      have hcap_init : ∀ z : ℤ,
          OriginalOuter.atom ((originalMixtures G cur_g).combine (originalMixtures G cur_g)).w
            ((originalMixtures G cur_g).combine (originalMixtures G cur_g)).x z ≤
            2 / (L cur_g * K_real) := by
        intro z
        refine (atom_combine_le_of_singleton _ _
          ((1 / ((G cur_g).card : ℝ) + 1 / ((G 1).card : ℝ)) / 2)
          (fun y => by simpa using hmix_small {y}) z).trans ?_
        exact hsum_cap0 cur_g hcur_mem
      have hpos_cur_sum : sumPos (sc.pos prev_g) (fun k => (sc.sumSpec cur_g k).cut)
          (sc.sumWarm cur_g) (d cur_g) ≤ n := by
        have hcur_eq : sc.pos cur_g =
            sumPos (sc.pos prev_g) (fun k => (sc.sumSpec cur_g k).cut) (sc.sumWarm cur_g) (d cur_g) +
              (sc.mergeSpec cur_g).cut + sc.mergeWarm cur_g := rfl
        omega
      have hsub_idx : cur_g - 1 = prev_g := rfl
      obtain ⟨s_cur, p_cur, st_cur, hsub_cur, ⟨x_cur, hxcur_eq, hxcur⟩, hM_cur, hsmall_cur,
        _hcap_cur, hrows_cur⟩ :=
        sum_trace_exists valid s_prev (d cur_g) (originalMixtures G cur_g) x_init hxinit_eq hxinit
          hM_prev (sc.sumSpec cur_g) (sc.sumWarm cur_g) n_real (L cur_g) K_real eps_max
          hn_real (hL_pos cur_g hcur_mem) hKr hpos_cur_sum
          (fun j hj => by simpa [hsub_idx] using hsum_cost cur_g hcur_mem j hj)
          (fun j hj => by simpa [hsub_idx] using hsum_fee cur_g hcur_mem j hj)
          (fun j hj => by simpa [hsub_idx] using hsum_warm cur_g hcur_mem j hj)
          (fun j hj => by simpa [hsub_idx] using hsum_prob cur_g hcur_mem j hj)
          hsmall_init hcap_init
          (fun j hj => hsum_cap_eq cur_g hcur_mem j hj)
          (fun j hj => hsum_pair_slack cur_g hcur_mem j hj)
          (fun j hj => hsum_small_next cur_g hcur_mem j hj)
          (fun j hj => hsum_b cur_g hcur_mem j hj)
          (fun j hj => hsum_eps cur_g hcur_mem j hj)
          (fun j hj => hsum_freq cur_g hcur_mem j hj)
      -- Merge p_cur and r_prev.out via adaptive_level_step
      have hcut_merge : sumPos (sc.pos prev_g) (fun k => (sc.sumSpec cur_g k).cut)
          (sc.sumWarm cur_g) (d cur_g) + (sc.mergeSpec cur_g).cut ≤ n := by
        have hcur_eq : sc.pos cur_g =
            sumPos (sc.pos prev_g) (fun k => (sc.sumSpec cur_g k).cut) (sc.sumWarm cur_g) (d cur_g) +
              (sc.mergeSpec cur_g).cut + sc.mergeWarm cur_g := rfl
        omega
      have hxprev_cur : ∀ b, x_prev b ∈ s_cur.val ∧ 0 < x_prev b ∧
          x_prev b ≤ 2 ^ (d cur_g) * prepScale M₀ d prev_g := by
        intro b
        have hp := hxprev b
        have h1 : 1 ≤ 2 ^ (d cur_g) := Nat.one_le_pow _ _ (by decide)
        exact ⟨hsub_cur hp.1, hp.2.1, hp.2.2.trans (Nat.le_mul_of_pos_left _ h1)⟩
      have hsmall_cur_m : ∀ U : Finset ℤ, U.card < D →
          setMass p_cur.w p_cur.x U ≤
            (sc.mergeSpec cur_g).C * ((U.card : ℝ) + (sc.mergeSpec cur_g).s₀) /
              (sc.mergeSpec cur_g).Wold := by
        intro U hU
        have hsc := hsmall_cur U hU
        have hmc := hmerge_small_cur cur_g hcur_mem2 U hU
        by_cases hd0 : d cur_g = 0
        · simp only [hd0, ↓reduceIte] at hsc
          simp only [hd0, ↓reduceIte] at hmc
          exact hsc.trans hmc
        · simp only [hd0, ↓reduceIte] at hsc
          simp only [hd0, ↓reduceIte] at hmc
          exact hsc.trans hmc
      have hsmall_old_m : ∀ U : Finset ℤ, U.card < D →
          setMass r_prev.out.w r_prev.out.x U ≤
            (sc.mergeSpec cur_g).C * ((U.card : ℝ) + (sc.mergeSpec cur_g).s₀) /
              (sc.mergeSpec cur_g).Wold := by
        intro U hU
        have hsp := hsmall_prev U hU
        have hmo := hmerge_small_old cur_g hcur_mem2 U hU
        by_cases hm0 : m = 0
        · subst hm0
          simp only [cur_g, ↓reduceIte] at hsp hmo
          exact hsp.trans hmo
        · have hne1 : m + 1 ≠ 1 := by omega
          have hne2 : cur_g ≠ 2 := by omega
          simp only [hne1, ↓reduceIte] at hsp
          simp only [hne2, ↓reduceIte, hsub_idx] at hmo
          exact hsp.trans hmo
      have hcap_merge : ∀ z : ℤ,
          OriginalOuter.atom (p_cur.combine r_prev.out).w (p_cur.combine r_prev.out).x z ≤
            (sc.mergeSpec cur_g).cap := by
        intro z
        refine (atom_combine_le_of_singleton p_cur r_prev.out _ ?_ z).trans
          (hmerge_cap cur_g hcur_mem2)
        intro y
        have hy := hsmall_cur_m {y} (by simp; omega)
        simpa using hy
      obtain ⟨s_mid, r_m, hsub_mid, hcard_m, hT_m, heps_m, hδ_m, hs_m, hη_m,
        ⟨x_out, hxout_eq, hxout⟩, hM_mid, hocc_m, hpair_m⟩ :=
        adaptive_level_step valid s_cur (sc.mergeSpec cur_g) hcut_merge p_cur r_prev.out
          x_cur x_prev hxcur_eq hxprev_eq hM_cur
          (by simpa [hsub_idx] using hmerge_cost cur_g hcur_mem2)
          (by simpa [hsub_idx] using hmerge_fee cur_g hcur_mem2)
          hxcur hxprev_cur hsmall_cur_m hsmall_old_m hcap_merge
          (by simpa [hsub_idx] using hmerge_prob cur_g hcur_mem2)
      have hwarm_bound : (sumPos (sc.pos prev_g) (fun k => (sc.sumSpec cur_g k).cut)
          (sc.sumWarm cur_g) (d cur_g) + (sc.mergeSpec cur_g).cut) + 1 * sc.mergeWarm cur_g ≤ n := by
        have hcur_eq : sc.pos cur_g =
            sumPos (sc.pos prev_g) (fun k => (sc.sumSpec cur_g k).cut) (sc.sumWarm cur_g) (d cur_g) +
              (sc.mergeSpec cur_g).cut + sc.mergeWarm cur_g := rfl
        omega
      obtain ⟨s_next, hsub_warm, hM_next⟩ :=
        actual_warmup_blocks valid s_mid D (2 ^ (d cur_g) * prepScale M₀ d prev_g) 1
          (sc.mergeWarm cur_g) hwarm_bound
          (fun j hj => by
            have hj0 : j = 0 := by omega
            subst hj0
            simpa [hsub_idx] using hmerge_warm cur_g hcur_mem2)
          hM_mid
      have hpos_eq : (sumPos (sc.pos prev_g) (fun k => (sc.sumSpec cur_g k).cut)
          (sc.sumWarm cur_g) (d cur_g) + (sc.mergeSpec cur_g).cut) + 1 * sc.mergeWarm cur_g =
          sc.pos cur_g := by
        simp [PrepSchedule.pos, prepPos, cur_g, prev_g]
      let s_final : Reach P (sc.pos cur_g) := hpos_eq ▸ s_next
      have hs_final_val : s_final.val = s_next.val := by
        exact reach_cast_val hpos_eq s_next
      have hne1 : m + 1 + 1 ≠ 1 := by omega
      refine ⟨s_final, p_cur.combine r_prev.out, r_m, .next tr_prev st_cur r_m,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hs_final_val]
        exact ((hsub_prev.trans hsub_cur).trans hsub_mid).trans hsub_warm
      · simpa [hne1] using hcard_m
      · simpa [hne1] using hT_m
      · simpa [hne1] using heps_m
      · refine ⟨x_out, hxout_eq, ?_⟩
        intro a
        rw [hs_final_val]
        exact ⟨hsub_warm (hxout a).1, (hxout a).2.1, (hxout a).2.2⟩
      · rw [hs_final_val]
        have hsc_eq : 2 ^ 1 * (2 ^ d cur_g * prepScale M₀ d prev_g) = prepScale M₀ d (m + 1 + 1) := by
          simp [prepScale, cur_g, prev_g]
        rwa [hsc_eq] at hM_next
      · intro U hU
        have hne1' : m + 1 + 1 ≠ 1 := by omega
        simp only [hne1', ↓reduceIte]
        rw [retained_out_set_mass]
        have hbr := hmerge_b cur_g hcur_mem2
        have hmass := all_small_sets_retained r_m.S r_m.pos r_m.sample (sc.mergeSpec cur_g).b₀
          (sc.mergeSpec cur_g).bmax hbr.1 hocc_m U (hbr.2 U hU)
        simpa [hcard_m] using hmass
      · simpa [hne1] using hocc_m
      · simpa [hne1] using hpair_m
      · intro h hh row hrow
        simp only [PreparationTrace.tree, RollingTree.rows, List.mem_cons, List.mem_append] at hrow
        rcases hrow with rfl | hcur_r | hprev_r
        · have hfs := hmerge_freq cur_g hcur_mem2
          have hrf := r_m.row_frequency h n_real hn_real hh
            (hδ_m.trans hfs.1) (hs_m.trans hfs.2.1) (hη_m ▸ hfs.2.2)
          exact ⟨hrf.2, hrf.1, heps_m.trans (hmerge_eps cur_g hcur_mem2).2⟩
        · exact hrows_cur h hh row hcur_r
        · exact hrows_prev h hh row hprev_r

/-- True Existential Chapter 5 Main Theorem (ROLLING-POOLS.md Lemma (1)):
Constructs the sequential preparations on route `P`, producing a final reachable state `s_final`,
a terminal `RetainedLevel`, a `PreparationTrace`, and a probability law `ν = r_final.out` supported
on positive pivots available in `s_final.val`, simultaneously satisfying all five inequalities of
ROLLING-POOLS.md Lemma (1). -/
theorem rolling_pools_lemma_one_existential {K : Type} [Field K] [CharZero K]
    {P : Route K} {n bound D M₀ g : ℕ} (valid : P.Valid bound n)
    (d : ℕ → ℕ) (sc : PrepSchedule P n D d) (s₀ : Reach P sc.pos₀)
    (G : ℕ → Finset ℕ) (L : ℕ → ℝ) (n_real K_real Z eps_max R η : ℝ)
    -- Structural and scale hypotheses from ROLLING-POOLS §1
    (hg : 1 ≤ g) (hd1 : 1 ≤ d 1) (hD2 : 2 ≤ D)
    (hd : (↑(indices g) : Set ℕ).PairwiseDisjoint G)
    (hn : 256 ≤ n_real) (hK : 1 ≤ K_real) (hZ : 1 ≤ Z) (hR : 0 ≤ R) (hη : 0 ≤ η)
    (hP : n_real / 2 ≤ ((sourceUnionOne g G).card : ℝ))
    (hG_sub : ∀ i ∈ indices g, G i ⊆ s₀.val)
    (hG_pos : ∀ z ∈ sourceUnionOne g G, 0 < z ∧ z ≤ M₀)
    (hM₀ : D ≤ (s₀.val.filter fun a => M₀ ≤ a).card)
    (hpos_end : sc.pos g ≤ n)
    (hbase : (2 : ℝ) ^ 20 ≤ L g)
    (hscale : ∀ i, 1 ≤ i → i < g → (3 / 2 : ℝ) * L (i + 1) ≤ L i)
    (hsize : ∀ i ∈ indices g, L i * (n_real / logTwo n_real) / 2 ≤ ((G i).card : ℝ) ∧
      ((G i).card : ℝ) ≤ 2 * L i * (n_real / logTwo n_real))
    (hh : ∀ i ∈ indices g, (2 : ℝ) ^ 71 * L i * logTwo (L i) ≤ ((2 ^ 16 * 2 ^ (d i) : ℕ) : ℝ))
    (hG : ∀ i ∈ indices g, 0 < (G i).card)
    (hd_log : ∀ i ∈ Icc 1 g, (d i : ℝ) ≤ 3 * (Real.log (L i) / Real.log 2))
    -- Row count & global exponent budget from schedule parameters
    (hrow_count : (((∑ i ∈ indices g, d i) + (g - 1) : ℕ) : ℝ) ≤ n_real ^ 4 / 2)
    (hexp_budget :
      (eps_max + n_real ^ (-1 / 5 : ℝ)) *
        (∑ i ∈ indices g, (2 * ((2 ^ 15 : ℕ) : ℝ)) * (2 : ℝ) ^ (d i)) ≤
        η * (R + 1) * Real.log 2)
    -- Per-preparation schedule hypotheses
    (hsum_cost : ∀ p ∈ Icc 1 g, ∀ j < d p, ∀ i,
      sumPos (sc.pos (p - 1)) (fun k => (sc.sumSpec p k).cut) (sc.sumWarm p) j +
        (sc.sumSpec p j).gate i < n →
      P.loss ⊤ (sumPos (sc.pos (p - 1)) (fun k => (sc.sumSpec p k).cut) (sc.sumWarm p) j +
        (sc.sumSpec p j).gate i) < D)
    (hsum_fee : ∀ p ∈ Icc 1 g, ∀ j < d p, ∀ i,
      sumPos (sc.pos (p - 1)) (fun k => (sc.sumSpec p k).cut) (sc.sumWarm p) j +
        (sc.sumSpec p j).gate i < n →
      (P.loss ⊤ (sumPos (sc.pos (p - 1)) (fun k => (sc.sumSpec p k).cut) (sc.sumWarm p) j +
        (sc.sumSpec p j).gate i) : ℝ) ≤ (sc.sumSpec p j).B)
    (hsum_warm : ∀ p ∈ Icc 1 g, ∀ j < d p, ∃ Gw : Finset ℕ,
      (∀ i < sc.sumWarm p j, i ∈ Gw →
        P.loss ⊤ (sumPos (sc.pos (p - 1)) (fun k => (sc.sumSpec p k).cut) (sc.sumWarm p) j +
          (sc.sumSpec p j).cut + i) < D) ∧
      D ≤ ((range (sc.sumWarm p j)).filter fun i => i ∈ Gw).card)
    (hsum_prob : ∀ p ∈ Icc 1 g, ∀ j < d p,
      (sc.sumSpec p j).ProbOk (2 ^ j * prepScale M₀ d (p - 1)))
    (hsum_small0 : ∀ p ∈ Icc 1 g, ∀ U : Finset ℤ, U.card < D →
      ((U.card : ℝ) / ((G p).card : ℝ) + (U.card : ℝ) / ((G 1).card : ℝ)) / 2 ≤
        (sc.sumSpec p 0).C * ((U.card : ℝ) + (sc.sumSpec p 0).s₀) / (sc.sumSpec p 0).Wold)
    (hsum_cap0 : ∀ p ∈ Icc 1 g,
      (1 / ((G p).card : ℝ) + 1 / ((G 1).card : ℝ)) / 2 ≤ 2 / (L p * K_real))
    (hsum_cap_eq : ∀ p ∈ Icc 1 g, ∀ j < d p,
      (sc.sumSpec p j).cap = 2 * (1.01 : ℝ) ^ j / (L p * K_real))
    (hsum_pair_slack : ∀ p ∈ Icc 1 g, ∀ j < d p,
      ∀ T ∈ Icc (sc.sumSpec p j).quota (2 * (sc.sumSpec p j).quota),
      (2 * (sc.sumSpec p j).Δ_pair T + ((sc.sumSpec p j).b_mult : ℝ)) / (T : ℝ) ^ 2 ≤
        0.003 / (L p * K_real))
    (hsum_small_next : ∀ p ∈ Icc 1 g, ∀ j, j + 1 < d p → ∀ U : Finset ℤ, U.card < D →
      16 * ((U.card : ℝ) + ((sc.sumSpec p j).b₀ : ℝ)) / ((sc.sumSpec p j).quota : ℝ) ≤
        (sc.sumSpec p (j + 1)).C * ((U.card : ℝ) + (sc.sumSpec p (j + 1)).s₀) /
          (sc.sumSpec p (j + 1)).Wold)
    (hsum_b : ∀ p ∈ Icc 1 g, ∀ j < d p,
      (sc.sumSpec p j).b₀ ≤ (sc.sumSpec p j).bmax ∧
      ∀ U : Finset ℤ, U.card < D → U.card ≤ (sc.sumSpec p j).bmax)
    (hsum_eps : ∀ p ∈ Icc 1 g, ∀ j < d p,
      (sc.sumSpec p j).ε ≤ 0.0001 ∧ (sc.sumSpec p j).ε ≤ eps_max)
    (hsum_freq : ∀ p ∈ Icc 1 g, ∀ j < d p,
      (sc.sumSpec p j).δ = n_real ^ (-9 / 20 : ℝ) ∧
      (sc.sumSpec p j).s_cut = n_real ^ (-1 / 4 : ℝ) ∧
      (sc.sumSpec p j).η_freq ≤ n_real ^ (-12 : ℝ))
    (hmerge_cost : ∀ p ∈ Icc 2 g, ∀ i,
      sumPos (sc.pos (p - 1)) (fun k => (sc.sumSpec p k).cut) (sc.sumWarm p) (d p) +
        (sc.mergeSpec p).gate i < n →
      P.loss ⊤ (sumPos (sc.pos (p - 1)) (fun k => (sc.sumSpec p k).cut) (sc.sumWarm p) (d p) +
        (sc.mergeSpec p).gate i) < D)
    (hmerge_fee : ∀ p ∈ Icc 2 g, ∀ i,
      sumPos (sc.pos (p - 1)) (fun k => (sc.sumSpec p k).cut) (sc.sumWarm p) (d p) +
        (sc.mergeSpec p).gate i < n →
      (P.loss ⊤ (sumPos (sc.pos (p - 1)) (fun k => (sc.sumSpec p k).cut) (sc.sumWarm p) (d p) +
        (sc.mergeSpec p).gate i) : ℝ) ≤ (sc.mergeSpec p).B)
    (hmerge_warm : ∀ p ∈ Icc 2 g, ∃ Gw : Finset ℕ,
      (∀ i < sc.mergeWarm p, i ∈ Gw →
        P.loss ⊤ (sumPos (sc.pos (p - 1)) (fun k => (sc.sumSpec p k).cut) (sc.sumWarm p) (d p) +
          (sc.mergeSpec p).cut + i) < D) ∧
      D ≤ ((range (sc.mergeWarm p)).filter fun i => i ∈ Gw).card)
    (hmerge_prob : ∀ p ∈ Icc 2 g,
      (sc.mergeSpec p).ProbOk (2 ^ (d p) * prepScale M₀ d (p - 1)))
    (hmerge_small_cur : ∀ p ∈ Icc 2 g, ∀ U : Finset ℤ, U.card < D →
      (if d p = 0 then (sc.sumSpec p 0).C * ((U.card : ℝ) + (sc.sumSpec p 0).s₀) / (sc.sumSpec p 0).Wold
       else 16 * ((U.card : ℝ) + ((sc.sumSpec p (d p - 1)).b₀ : ℝ)) / ((sc.sumSpec p (d p - 1)).quota : ℝ)) ≤
        (sc.mergeSpec p).C * ((U.card : ℝ) + (sc.mergeSpec p).s₀) / (sc.mergeSpec p).Wold)
    (hmerge_small_old : ∀ p ∈ Icc 2 g, ∀ U : Finset ℤ, U.card < D →
      (if p = 2 then
          16 * ((U.card : ℝ) + ((sc.sumSpec 1 (d 1 - 1)).b₀ : ℝ)) / ((sc.sumSpec 1 (d 1 - 1)).quota : ℝ)
       else
          16 * ((U.card : ℝ) + ((sc.mergeSpec (p - 1)).b₀ : ℝ)) / ((sc.mergeSpec (p - 1)).quota : ℝ)) ≤
        (sc.mergeSpec p).C * ((U.card : ℝ) + (sc.mergeSpec p).s₀) / (sc.mergeSpec p).Wold)
    (hmerge_cap : ∀ p ∈ Icc 2 g,
      (sc.mergeSpec p).C * (1 + (sc.mergeSpec p).s₀) / (sc.mergeSpec p).Wold ≤ (sc.mergeSpec p).cap)
    (hmerge_b : ∀ p ∈ Icc 2 g,
      (sc.mergeSpec p).b₀ ≤ (sc.mergeSpec p).bmax ∧
      ∀ U : Finset ℤ, U.card < D → U.card ≤ (sc.mergeSpec p).bmax)
    (hmerge_eps : ∀ p ∈ Icc 2 g, (sc.mergeSpec p).ε ≤ 0.0001 ∧ (sc.mergeSpec p).ε ≤ eps_max)
    (hmerge_freq : ∀ p ∈ Icc 2 g,
      (sc.mergeSpec p).δ = n_real ^ (-9 / 20 : ℝ) ∧
      (sc.mergeSpec p).s_cut = n_real ^ (-1 / 4 : ℝ) ∧
      (sc.mergeSpec p).η_freq ≤ n_real ^ (-12 : ℝ))
    -- Terminal level parameter calibration (matching ROLLING-POOLS §4)
    (j_final : ℕ)
    (hj_pos : 1 ≤ j_final)
    (hj_log : (j_final : ℝ) ≤ 3 * (Real.log (L g) / Real.log 2))
    (hW_final : let sp_f := if g = 1 then sc.sumSpec 1 (d 1 - 1) else sc.mergeSpec g
      (2 : ℝ) ^ 22 * K_real ≤ (sp_f.quota : ℝ))
    (hb₀_final : let sp_f := if g = 1 then sc.sumSpec 1 (d 1 - 1) else sc.mergeSpec g
      (sp_f.b₀ : ℝ) ≤ K_real / (L g) ^ 2 + 1)
    (h128_final : let sp_f := if g = 1 then sc.sumSpec 1 (d 1 - 1) else sc.mergeSpec g
      ∀ A : Finset ℤ, (A.card : ℝ) ≤ 128 * K_real → A.card ≤ sp_f.bmax)
    (hpair_final_param : let sp_f := if g = 1 then sc.sumSpec 1 (d 1 - 1) else sc.mergeSpec g
      ∀ T ∈ Icc sp_f.quota (2 * sp_f.quota),
        sp_f.cap + (2 * sp_f.Δ_pair T + (sp_f.b_mult : ℝ)) / (T : ℝ) ^ 2 ≤
          (2 * (1.01 : ℝ) ^ (j_final - 1) + 0.003) / (L g * K_real))
    -- Sampling charge decomposition across preparations (ROLLING-POOLS §2)
    (J_good J_def : ℕ → ℝ)
    (hgood_bound : ∀ i ∈ Icc 1 g,
      J_good i ≤ 644 * (L i) ^ (-1 / 30 : ℝ) +
        16 * ((Real.log (L i) / Real.log 2) ^ 5 + 1) *
          (2 : ℝ) ^ (-((Real.log (L i) / Real.log 2) ^ (2 / 5 : ℝ) / 64)))
    (hdef_zero : ∀ i ∈ Icc 1 g, Z < L i → J_def i ≤ 0)
    (hdef_bound : ∀ i ∈ Icc 1 g, L i ≤ Z → J_def i ≤ 1288 * (L i) ^ (1 / 20 : ℝ)) :
    ∃ (s_final : Reach P (sc.pos g)) (M_final : Law) (r_final : RetainedLevel M_final)
      (_trace : PreparationTrace (originalMixtures G) d g r_final.out),
      let ν := r_final.out
      (∃ x_out : ν.A → ℕ, (∀ a, ν.x a = (x_out a : ℤ)) ∧ (∀ a, x_out a ∈ s_final.val ∧ 0 < x_out a)) ∧
      (∀ a : ℤ,
        OriginalOuter.atom (sampleWeight ν.w (2 ^ 16)) (samples ν.x (2 ^ 16)) a ≤
          (2 : ℝ) ^ (η * (R + 1)) *
            ((2 : ℝ) ^ 62 * (logTwo n_real / (sourceUnionOne g G).card) *
              (2 : ℝ) ^ (-target (sourceUnionOne g G) (logTwo n_real)) + n_real ^ (-8 : ℝ))) ∧
      (∀ A : Finset ℤ, (A.card : ℝ) ≤ 128 * K_real → setMass ν.w ν.x A ≤ (1 : ℝ) / 1000) ∧
      (∀ z : ℤ,
        OriginalOuter.atom (ν.combine ν).w (ν.combine ν).x z ≤
          1 / (K_real * (L g) ^ (9 / 10 : ℝ))) ∧
      (∃ C_J : ℝ, 0 ≤ C_J ∧
        (∑ i ∈ Icc 1 g, (J_good i + J_def i)) ≤ C_J * (1 + Z ^ (1 / 20 : ℝ))) ∧
      (∀ i ∈ Icc 1 g,
        (∑ j ∈ Icc 1 (d i + 1), (poolSize K_real (L i) j : ℝ)) ≤ 644 * K_real * (L i) ^ (1 / 20 : ℝ)) := by
  have hL_pos : ∀ i ∈ Icc 1 g, 0 < L i := by
    intro i hi
    obtain ⟨hi1, hig⟩ := mem_Icc.1 hi
    obtain ⟨m, hm⟩ : ∃ m, g - i = m := ⟨g - i, rfl⟩
    have hLge : L g ≤ L i := by
      induction m generalizing i with
      | zero =>
        have : i = g := by omega
        subst this; exact le_rfl
      | succ m ihm =>
        have hlt : i < g := by omega
        have hnext := ihm (i + 1) (mem_Icc.2 ⟨by omega, by omega⟩) (by omega) (by omega) (by omega)
        have hst := hscale i hi1 hlt
        have hpos_next : 0 ≤ L (i + 1) := by linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ 20 by positivity]
        linarith
    linarith [show (0 : ℝ) < (2 : ℝ) ^ 20 by positivity]
  obtain ⟨s_final, M_final, r_final, trace, _hsub, hcard_f, hT_f, heps_f,
    ⟨x_out, hxout_eq, hxout⟩, _hM_f, _hsmall_f, hocc_f, hpair_f, hrows_f⟩ :=
    preparation_trace_exists valid d sc s₀ G L n_real K_real eps_max hg hd1 hD2 hn
      (by linarith) hL_pos hG hG_sub hG_pos hM₀ hpos_end
      hsum_cost hsum_fee hsum_warm hsum_prob hsum_small0 hsum_cap0 hsum_cap_eq hsum_pair_slack
      hsum_small_next hsum_b hsum_eps hsum_freq
      hmerge_cost hmerge_fee hmerge_warm hmerge_prob hmerge_small_cur hmerge_small_old
      hmerge_cap hmerge_b hmerge_eps hmerge_freq
  let sp_f := if g = 1 then sc.sumSpec 1 (d 1 - 1) else sc.mergeSpec g
  have hcount_tr : ((trace.tree.rows (2 ^ 15)).length : ℝ) ≤ n_real ^ 4 / 2 := by
    rw [trace.rows_length (2 ^ 15)]
    exact hrow_count
  have herror_tr : ∀ row ∈ trace.tree.rows (2 ^ 15), row.err ≤ 2 * n_real ^ (-12 : ℝ) := by
    intro row hrow
    exact (hrows_f (2 ^ 15) (by norm_num) row hrow).1
  have hrej_tr : (∑ i : Fin (trace.tree.rows (2 ^ 15)).length,
      (((trace.tree.rows (2 ^ 15))[i.val]).exponent : ℝ) *
        ((trace.tree.rows (2 ^ 15))[i.val]).eps) +
      (∑ i : Fin (trace.tree.rows (2 ^ 15)).length,
        (((trace.tree.rows (2 ^ 15))[i.val]).exponent : ℝ) *
          ((trace.tree.rows (2 ^ 15))[i.val]).rel) ≤ η * (R + 1) * Real.log 2 := by
    have hsum_exp := trace.exponent_sum (2 ^ 15)
    rw [list_sum_rows] at hsum_exp
    have h1 : (∑ i : Fin (trace.tree.rows (2 ^ 15)).length,
        (((trace.tree.rows (2 ^ 15))[i.val]).exponent : ℝ) *
          ((trace.tree.rows (2 ^ 15))[i.val]).eps) ≤
        eps_max * (∑ i : Fin (trace.tree.rows (2 ^ 15)).length,
          (((trace.tree.rows (2 ^ 15))[i.val]).exponent : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      have he := (hrows_f (2 ^ 15) (by norm_num) (trace.tree.rows (2 ^ 15))[i.val] (List.getElem_mem i.isLt)).2.2
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)
    have h2 : (∑ i : Fin (trace.tree.rows (2 ^ 15)).length,
        (((trace.tree.rows (2 ^ 15))[i.val]).exponent : ℝ) *
          ((trace.tree.rows (2 ^ 15))[i.val]).rel) =
        n_real ^ (-1 / 5 : ℝ) * (∑ i : Fin (trace.tree.rows (2 ^ 15)).length,
          (((trace.tree.rows (2 ^ 15))[i.val]).exponent : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [(hrows_f (2 ^ 15) (by norm_num) (trace.tree.rows (2 ^ 15))[i.val] (List.getElem_mem i.isLt)).2.1, mul_comm]
    have heps_nn : 0 ≤ eps_max := by
      have h1m : (1 : ℕ) ∈ Icc 1 g := mem_Icc.2 ⟨le_rfl, hg⟩
      have h0 := (sc.sumSpec 1 0).hε0
      have hle := (hsum_eps 1 h1m 0 (by omega)).2
      linarith
    have hcoeff_nn : 0 ≤ eps_max + n_real ^ (-1 / 5 : ℝ) := by positivity
    calc
      _ ≤ (eps_max + n_real ^ (-1 / 5 : ℝ)) *
          (∑ i : Fin (trace.tree.rows (2 ^ 15)).length,
            (((trace.tree.rows (2 ^ 15))[i.val]).exponent : ℝ)) := by
        rw [add_mul]
        exact add_le_add h1 h2.le
      _ ≤ (eps_max + n_real ^ (-1 / 5 : ℝ)) *
          (∑ i ∈ indices g, (2 * ((2 ^ 15 : ℕ) : ℝ)) * (2 : ℝ) ^ (d i)) :=
        mul_le_mul_of_nonneg_left hsum_exp hcoeff_nn
      _ ≤ η * (R + 1) * Real.log 2 := hexp_budget
  have hbmax_f : sp_f.b₀ ≤ sp_f.bmax := by
    dsimp only [sp_f]
    split_ifs with hg1
    · subst hg1
      exact (hsum_b 1 (mem_Icc.2 ⟨le_rfl, le_rfl⟩) (d 1 - 1) (by omega)).1
    · exact (hmerge_b g (mem_Icc.2 ⟨by omega, le_rfl⟩)).1
  have heps_f_0001 : r_final.eps ≤ 0.0001 := by
    refine heps_f.trans ?_
    split_ifs with hg1
    · subst hg1
      exact (hsum_eps 1 (mem_Icc.2 ⟨le_rfl, le_rfl⟩) (d 1 - 1) (by omega)).1
    · exact (hmerge_eps g (mem_Icc.2 ⟨by omega, le_rfl⟩)).1
  have hT_f_mem : r_final.T ∈ Icc sp_f.quota (2 * sp_f.quota) := by
    refine mem_Icc.2 ⟨?_, hT_f⟩
    have := r_final.length_eq
    change sp_f.quota ≤ r_final.T
    have hc : r_final.S.card = sp_f.quota := hcard_f
    omega
  have hpair_f_cal : ∀ z : ℤ,
      OriginalOuter.atom (prodWeight (prefixWeight : Fin r_final.T → ℝ) prefixWeight)
        (fun p => r_final.sample p.1 + r_final.sample p.2) z ≤
        (2 * (1.01 : ℝ) ^ (j_final - 1) + 0.003) / (L g * K_real) :=
    fun z => (hpair_f z).trans (hpair_final_param r_final.T hT_f_mem)
  have hmain := rolling_pools_lemma_one r_final trace L n_real K_real Z
    hd (by linarith) hK hZ hP (fun z hz => (hG_pos z hz).1) hbase hscale hsize hh hG hd_log
    R η hR hη hcount_tr herror_tr hrej_tr
    sp_f.b₀ sp_f.bmax j_final (by simpa [hcard_f] using hW_final) hb₀_final hbmax_f h128_final
    hocc_f hj_pos hj_log heps_f_0001 hpair_f_cal
    J_good J_def hgood_bound hdef_zero hdef_bound
  exact ⟨s_final, M_final, r_final, trace,
    ⟨x_out, hxout_eq, fun a => ⟨(hxout a).1, (hxout a).2.1⟩⟩,
    hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2.1, hmain.2.2.2.2⟩

end
end MultiplicationBudget.RollingFourier

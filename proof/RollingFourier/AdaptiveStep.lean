module
public import RollingFourier.AdaptiveLevel
public import RollingFourier.RetainedFrequency
public import RollingFourier.EmpiricalProjection
public import RollingFourier.SparseWarmup

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open MeasureTheory Finset OriginalOuter CutRanks Variations Specialization ProjectiveSections LocalFlags
open scoped NNReal
noncomputable section

/-- Single-level existential construction of an actual `RetainedLevel (p.combine q)` on a route `P`,
jointly discharging the adaptive rejection budget, frequency approximation, occupancy check,
multiplicity check, and empirical pair self-convolution check. -/
theorem adaptive_step_exists {K : Type} [Field K] [CharZero K]
    {P : Route K} {n bound pos : ℕ} (valid : P.Valid bound n) (s : Reach P pos)
    (gate : ℕ → ℕ) (hg : StrictMono gate) (N cut quota : ℕ) (hcut : pos + cut ≤ n)
    (hgate : ∀ i < N, gate i < cut) (hquota : 0 < quota) (hN : 0 < N) (h2qN : 2 * quota ≤ N)
    (p q : Law) (xp : p.A → ℕ) (yq : q.A → ℕ)
    (hxp_eq : ∀ a, p.x a = (xp a : ℤ)) (hyq_eq : ∀ b, q.x b = (yq b : ℤ))
    (D M : ℕ) (hM : D ≤ (s.val.filter fun a => M ≤ a).card)
    (hcost : ∀ i, pos + gate i < n → P.loss ⊤ (pos + gate i) < D)
    (hxp : ∀ a, xp a ∈ s.val ∧ 0 < xp a ∧ xp a ≤ M)
    (hyq : ∀ b, yq b ∈ s.val ∧ 0 < yq b ∧ yq b ≤ M)
    (C Wold s₀ : ℝ) (hC : 0 ≤ C) (hWold : 0 < Wold) (hs₀ : 0 ≤ s₀)
    (hsmall₁ : ∀ U, U.card < D → setMass p.w p.x U ≤ C * ((U.card : ℝ) + s₀) / Wold)
    (hsmall₂ : ∀ U, U.card < D → setMass q.w q.x U ≤ C * ((U.card : ℝ) + s₀) / Wold)
    (B : ℝ≥0) (hfee : ∀ i, pos + gate i < n → (P.loss ⊤ (pos + gate i) : ℝ) ≤ B)
    (α ε Δw Δr : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) (hα : α * (N : ℝ) = 2 * quota)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hΔw : 0 ≤ Δw) (hΔr : 0 ≤ Δr)
    (hcrude : C * ((B : ℝ) + 2 * s₀) / Wold ≤ ε / 4)
    (cap : ℝ) (hcap0 : 0 ≤ cap) (hcap : ∀ z, OriginalOuter.atom (p.combine q).w (p.combine q).x z ≤ cap)
    (b₀ bmax b_mult : ℕ) (V : Finset ℤ)
    (δ s_cut η_freq : ℝ) (hδ : 0 ≤ δ) (hs_cut : 0 < s_cut) (hη_freq : 0 < η_freq)
    (Δ_pair : ℕ → ℝ) (hΔ_pair : ∀ T ∈ Icc quota (2 * quota), 0 ≤ Δ_pair T)
    (hprob :
      let η_emp :=
        (∑ c ∈ Icc b₀ bmax, (N.choose (16 * c) : ℝ) * ((16 * c).choose c : ℝ) * ((c : ℝ) * cap) ^ (15 * c)) +
        (N.choose (b_mult + 1) : ℝ) * cap ^ b_mult +
        (∑ T ∈ Icc quota (2 * quota), (4 * Real.exp (-(T : ℝ) * δ ^ 2 / 8)) / η_freq) +
        (∑ T ∈ Icc quota (2 * quota), (V.card : ℝ) * Real.exp (-(Δ_pair T) ^ 2 / (2 * (T : ℝ) * (b_mult : ℝ) ^ 2)))
      Real.exp (-(quota : ℝ) ^ 2 / (8 * (N : ℝ))) +
      Real.exp (-(ε * (quota : ℝ) / 2) ^ 2 / (2 * (N : ℝ))) +
      (η_emp + (Real.exp (-Δw ^ 2 / (2 * (N : ℝ) * (B : ℝ) ^ 2)) +
        Real.exp (-Δr ^ 2 / (2 * (N : ℝ))))) < 1) :
    ∃ (act : ℕ → Option (ℕ × ℕ)) (r : RetainedLevel (p.combine q)),
      let s' := replayPrefix valid s act cut hcut
      r.S.card = quota ∧
      r.T ≤ 2 * quota ∧
      r.eps ≤ ε ∧
      r.δ = δ ∧
      r.s = s_cut ∧
      r.η = η_freq ∧
      (∃ x_out : r.out.A → ℕ,
        (∀ a, r.out.x a = (x_out a : ℤ)) ∧
        (∀ a, x_out a ∈ s'.val ∧ 0 < x_out a ∧ x_out a ≤ 2 * M)) ∧
      (D ≤ (s'.val.filter fun a => M ≤ a).card) ∧
      (∀ i : Fin r.T, 0 < r.sample i ∧ r.sample i ≤ 2 * (M : ℤ)) ∧
      (∀ b, b₀ ≤ b → b ≤ bmax →
        ¬ ∃ J : Finset (Fin r.T), J.card = 16 * b ∧ (J.image r.sample).card ≤ b) ∧
      (∀ z ∈ V,
        OriginalOuter.atom (prodWeight (prefixWeight : Fin r.T → ℝ) prefixWeight)
          (fun ab => r.sample ab.1 + r.sample ab.2) z ≤
          cap + (2 * Δ_pair r.T + (b_mult : ℝ)) / (r.T : ℝ) ^ 2) := by
  classical
  let _ : MeasurableSpace p.A := ⊤
  let _ : MeasurableSingletonClass p.A := ⟨fun _ => trivial⟩
  let _ : MeasurableSpace q.A := ⊤
  let _ : MeasurableSingletonClass q.A := ⟨fun _ => trivial⟩
  let prefixes := Icc quota (2 * quota)
  have hpref : ∀ T ∈ prefixes, 0 < T ∧ T ≤ N := by
    intro T hT
    obtain ⟨h1, h2⟩ := mem_Icc.1 hT
    exact ⟨by omega, by omega⟩
  let Eocc : Set (Fin N → p.A × q.A) := ⋃ c ∈ Icc b₀ bmax, {ω | ∃ J : Finset (Fin N),
    J.card = 16 * c ∧ (J.image (fun i => (p.combine q).x (ω i))).card ≤ c}
  let Efreq : Set (Fin N → p.A × q.A) := ⋃ T ∈ prefixes, {ω | ∃ ht : T ≤ N,
    η_freq ≤ (volume.restrict (Set.Icc (0 : ℝ) 1)).real
      {t | δ ≤ ‖WeightedSinc.fourier (prefixWeight : Fin T → ℝ)
        (fun i => (p.combine q).x (ω (Fin.castLE ht i))) t -
          WeightedSinc.fourier (p.combine q).w (p.combine q).x t‖}}
  let Epair : Set (ℕ → p.A × q.A) := ⋃ T ∈ prefixes, ⋃ z ∈ V, {ω | (∑ i ∈ range T, (i : ℝ) * cap) + Δ_pair T ≤
    ∑ i ∈ range T, (noExcess (fun i ω => ω i) (p.combine q).x i (b_mult : ℝ)).indicator
      (fun ω => ∑ j ∈ range i, if (p.combine q).x (ω j) + (p.combine q).x (ω i) = z then (1 : ℝ) else 0) ω}
  let bad_emp : Set (ℕ → p.A × q.A) :=
    ((fun ω (i : Fin N) => ω i.val) ⁻¹' (Eocc ∪ multiplicityBad (p.combine q).x N b_mult ∪ Efreq)) ∪ Epair
  have hbad_bound := common_empirical_failure_bound (A := p.A × q.A)
    (p.combine q).w (p.combine q).x (p.combine q).nonneg (p.combine q).total
    cap hcap0 hcap N b₀ bmax b_mult prefixes hpref V δ η_freq hδ hη_freq Δ_pair hΔ_pair
  have hsmall₁' : ∀ U, U.card < D → setMass p.w (fun a => (xp a : ℤ)) U ≤ C * ((U.card : ℝ) + s₀) / Wold := by
    intro U hU
    have hfun : (fun a => (xp a : ℤ)) = p.x := funext (fun a => (hxp_eq a).symm)
    rw [hfun]
    exact hsmall₁ U hU
  have hsmall₂' : ∀ U, U.card < D → setMass q.w (fun b => (yq b : ℤ)) U ≤ C * ((U.card : ℝ) + s₀) / Wold := by
    intro U hU
    have hfun : (fun b => (yq b : ℤ)) = q.x := funext (fun b => (hyq_eq b).symm)
    rw [hfun]
    exact hsmall₂ U hU
  obtain ⟨ω, S, hcard, hfilled, hlen, _hS, hlt_eps, hle_2q, hnot_bad, _hcharge, hpivots⟩ :=
    adaptive_level_complete valid s gate hg N cut quota hcut hgate hquota hN
      xp yq p.w q.w p.nonneg p.total q.nonneg q.total D M hM hcost hxp hyq
      C Wold s₀ hC hWold hs₀ hsmall₁' hsmall₂' B hfee α ε Δw Δr
      hα0 hα1 hα hε0 hε1 hΔw hΔr hcrude bad_emp _ hbad_bound hprob
  let h := historyAt quota (adaptiveAllowed valid s gate (fun a : p.A × q.A => xp a.1) (fun a : p.A × q.A => yq a.2)) N ω
  change h.proposals.length = quota + h.rejected at hlen
  change (h.proposals.length : ℝ) < (1 + ε) * (quota : ℝ) at hlt_eps
  have hT_mem : h.proposals.length ∈ prefixes := by
    refine mem_Icc.2 ⟨?_, hle_2q⟩
    omega
  have hT_le_N : h.proposals.length ≤ N := (hpref h.proposals.length hT_mem).2
  have hT_pos : 0 < h.proposals.length := (hpref h.proposals.length hT_mem).1
  have hnot_pre : (fun i : Fin N => ω.2 i.val) ∉ Eocc ∪ multiplicityBad (p.combine q).x N b_mult ∪ Efreq :=
    fun hmem => hnot_bad (Or.inl hmem)
  have hnot_pair : ω.2 ∉ Epair := fun hmem => hnot_bad (Or.inr hmem)
  have hnot_occ : (fun i : Fin N => ω.2 i.val) ∉ Eocc := fun hmem => hnot_pre (Or.inl (Or.inl hmem))
  have hnot_mult : (fun i : Fin N => ω.2 i.val) ∉ multiplicityBad (p.combine q).x N b_mult :=
    fun hmem => hnot_pre (Or.inl (Or.inr hmem))
  have hnot_freq_N : (fun i : Fin N => ω.2 i.val) ∉ Efreq := fun hmem => hnot_pre (Or.inr hmem)
  have hnot_freq : ω.2 ∉ frequencyBad (p.combine q) prefixes δ η_freq := by
    intro hmem
    obtain ⟨T, hT, hbad⟩ := Set.mem_iUnion₂.1 hmem
    apply hnot_freq_N
    refine Set.mem_iUnion.2 ⟨T, Set.mem_iUnion.2 ⟨hT, (hpref T hT).2, ?_⟩⟩
    exact hbad
  have hSpos : 0 < S.card := by omega
  have hT_eq : h.proposals.length = S.card + h.rejected := by omega
  let r : RetainedLevel (p.combine q) :=
    retainedLevelOfSuccess (p.combine q) ω.2 h.proposals.length S hSpos h.rejected
      hT_eq prefixes hT_mem δ s_cut η_freq hδ hs_cut hnot_freq
  let act := globalHistoryAction gate h (fun a : p.A × q.A => xp a.1) (fun a : p.A × q.A => yq a.2)
  refine ⟨act, r, hcard, hle_2q, ?_, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · -- r.eps ≤ ε
    unfold RetainedLevel.eps
    have hq_pos : (0 : ℝ) < (r.S.card : ℝ) := by exact_mod_cast hSpos
    rw [div_le_iff₀ hq_pos]
    have hlen_R : (h.proposals.length : ℝ) = (quota : ℝ) + (h.rejected : ℝ) := by exact_mod_cast hlen
    have hcard_R : (r.S.card : ℝ) = (quota : ℝ) := by exact_mod_cast hcard
    change (h.rejected : ℝ) ≤ ε * (r.S.card : ℝ)
    rw [hcard_R]
    linarith [show (1 + ε) * (quota : ℝ) = (quota : ℝ) + ε * (quota : ℝ) by ring]
  · -- x_out in s'.val, positive, <= 2*M
    refine ⟨fun a => xp (ω.2 a.val.val).1 + yq (ω.2 a.val.val).2, ?_, ?_⟩
    · intro a
      change (p.combine q).x (ω.2 a.val.val) = ((xp (ω.2 a.val.val).1 + yq (ω.2 a.val.val).2 : ℕ) : ℤ)
      simp only [Law.combine, hxp_eq, hyq_eq, Nat.cast_add]
    · intro a
      dsimp only
      refine ⟨hpivots a.val a.property, ?_, ?_⟩
      · have h1 := (hxp (ω.2 a.val.val).1).2.1
        have h2 := (hyq (ω.2 a.val.val).2).2.1
        omega
      · have h1 := (hxp (ω.2 a.val.val).1).2.2
        have h2 := (hyq (ω.2 a.val.val).2).2.2
        omega
  · -- D ≤ (s'.val.filter (M ≤ ·)).card by monotonicity
    have hmono_cut : s.val ⊆ (replayPrefix valid s act cut hcut).val := by
      have H : ∀ k (hk : pos + k ≤ n), s.val ⊆ (replayPrefix valid s act k hk).val := by
        intro k hk
        induction k with
        | zero => exact Subset.rfl
        | succ k ih => exact (ih (by omega)).trans (replayPrefix_mono valid s act k hk)
      exact H cut hcut
    exact hM.trans (card_le_card (filter_subset_filter _ hmono_cut))
  · -- sample range 0 < r.sample i <= 2*M
    intro i
    change 0 < (p.combine q).x (ω.2 i.val) ∧ (p.combine q).x (ω.2 i.val) ≤ 2 * (M : ℤ)
    simp only [Law.combine, hxp_eq, hyq_eq]
    have h1 := (hxp (ω.2 i.val).1).2
    have h2 := (hyq (ω.2 i.val).2).2
    omega
  · -- occupancy check on r.sample
    intro b hb0 hbmax
    have hgoodN : ¬ ∃ J : Finset (Fin N), J.card = 16 * b ∧
        (J.image (fun i => (p.combine q).x (ω.2 i.val))).card ≤ b := by
      intro H
      apply hnot_occ
      exact Set.mem_iUnion.2 ⟨b, Set.mem_iUnion.2 ⟨mem_Icc.2 ⟨hb0, hbmax⟩, H⟩⟩
    exact occupancy_prefix_restrict h.proposals.length N hT_le_N (fun i => (p.combine q).x (ω.2 i)) b hgoodN
  · -- empirical pair self-convolution check on r.sample
    intro z hz
    have hmult := multiplicity_good_count (p.combine q).x ω.2 N b_mult hnot_mult
    have hpair_le : (∑ i ∈ range h.proposals.length,
        (noExcess (fun i ω => ω i) (p.combine q).x i (b_mult : ℝ)).indicator
          (fun ω => ∑ j ∈ range i, if (p.combine q).x (ω j) + (p.combine q).x (ω i) = z then (1 : ℝ) else 0) ω.2) ≤
        (∑ i ∈ range h.proposals.length, (i : ℝ) * cap) + Δ_pair h.proposals.length := by
      by_contra! hgt
      apply hnot_pair
      exact Set.mem_iUnion.2 ⟨h.proposals.length, Set.mem_iUnion.2 ⟨hT_mem,
        Set.mem_iUnion.2 ⟨z, Set.mem_iUnion.2 ⟨hz, hgt.le⟩⟩⟩⟩
    exact empirical_prefix_pair_from_checks (p.combine q).x ω.2 N h.proposals.length hT_le_N hT_pos
      z cap (Δ_pair h.proposals.length) (b_mult : ℝ) hcap0 (Nat.cast_nonneg b_mult) hmult hpair_le

end
end MultiplicationBudget.RollingFourier

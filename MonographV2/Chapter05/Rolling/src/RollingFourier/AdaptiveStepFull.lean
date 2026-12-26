module
public import RollingFourier.AdaptiveLevel
public import RollingFourier.RetainedFrequency
public import RollingFourier.EmpiricalProjection
public import RollingFourier.EmpiricalJoint
public import RollingFourier.SparseWarmup

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open MeasureTheory Finset OriginalOuter CutRanks Variations Specialization ProjectiveSections LocalFlags
open scoped NNReal
noncomputable section

/-- The actual unused ordinary amount `e_i = c_i - ℓ_i` (`ROLLING-POOLS.md` §1) at offset `k`
along an actual executed route schedule `act` starting at `(pos, s)`. -/
def routeOrdinaryLoss {K : Type} [Field K] [CharZero K]
    {P : Route K} {n bound pos : ℕ} (valid : P.Valid bound n) (s : Reach P pos)
    (act : ℕ → Option (ℕ × ℕ)) (k : ℕ) : ℝ :=
  if hk : pos + k < n then
    let q := replayPrefix valid s act k hk.le
    let gp := choose_gate_plan valid hk q.property
    ((P.loss ⊤ (pos + k) - charge q.val gp.a gp.b gp.z : ℕ) : ℝ)
  else 0

lemma routeOrdinaryLoss_nonneg {K : Type} [Field K] [CharZero K]
    {P : Route K} {n bound pos : ℕ} (valid : P.Valid bound n) (s : Reach P pos)
    (act : ℕ → Option (ℕ × ℕ)) (k : ℕ) :
    0 ≤ routeOrdinaryLoss valid s act k := by
  unfold routeOrdinaryLoss
  split_ifs <;> positivity

/-- Pointwise atom bound for `r.out` from multiplicity check `multiplicityBad` on prefix `2 * quota`. -/
lemma out_atom_le_of_mult {M : Law} (r : RetainedLevel M)
    (b_mult : ℕ) (hmult : ∀ z : ℤ, ((univ.filter fun i : Fin r.T => r.sample i = z).card : ℝ) ≤ b_mult)
    (z : ℤ) :
    OriginalOuter.atom r.out.w r.out.x z ≤ (b_mult : ℝ) / (r.S.card : ℝ) := by
  unfold OriginalOuter.atom
  rw [← sum_filter]
  have hSpos : (0 : ℝ) < (r.S.card : ℝ) := by exact_mod_cast r.pos
  have hsum : (∑ a ∈ univ.filter (fun a : r.out.A => r.out.x a = z), r.out.w a) =
      (((univ.filter (fun a : r.out.A => r.out.x a = z)).card : ℝ)) / (r.S.card : ℝ) := by
    have hconst : ∀ a ∈ univ.filter (fun a : r.out.A => r.out.x a = z), r.out.w a = 1 / (r.S.card : ℝ) := by
      intro a _
      change (1 : ℝ) / (Fintype.card r.S : ℝ) = 1 / (r.S.card : ℝ)
      rw [Fintype.card_coe]
    rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul]
    ring
  rw [hsum]
  apply div_le_div_of_nonneg_right _ hSpos.le
  have hcard : (univ.filter (fun a : r.out.A => r.out.x a = z)).card ≤
      (univ.filter (fun i : Fin r.T => r.sample i = z)).card := by
    change (univ.filter (fun a : r.S => r.sample a.val = z)).card ≤ _
    calc
      (univ.filter (fun a : r.S => r.sample a.val = z)).card
        = ((univ.filter (fun a : r.S => r.sample a.val = z)).image Subtype.val).card :=
          (card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ (univ.filter (fun i : Fin r.T => r.sample i = z)).card := by
          apply card_le_card
          intro i hi
          rw [mem_image] at hi
          obtain ⟨a, ha, rfl⟩ := hi
          rw [mem_filter] at ha ⊢
          exact ⟨mem_univ _, ha.2⟩
  exact (Nat.cast_le.2 hcard).trans (hmult z)

/-- Transfer cross-convolution atom bound from the prefix law `r.sample` (length `r.T`)
to the retained law `r.out` (size `r.S.card = quota`) via `r.T ≤ (1 + r.eps) * r.S.card`. -/
lemma out_combine_zeta_atom_le {M : Law} (r : RetainedLevel M) (ζ : Law)
    (b_cap : ℝ) (z : ℤ)
    (hpref : (∑ i : Fin r.T, OriginalOuter.atom ζ.w ζ.x (z - r.sample i)) / (r.T : ℝ) ≤ b_cap) :
    OriginalOuter.atom (r.out.combine ζ).w (r.out.combine ζ).x z ≤
      ((r.T : ℝ) / (r.S.card : ℝ)) * b_cap := by
  have hSpos : (0 : ℝ) < (r.S.card : ℝ) := by exact_mod_cast r.pos
  have hTpos : (0 : ℝ) < (r.T : ℝ) := by
    have hle : r.S.card ≤ r.T := by have := r.length_eq; omega
    exact_mod_cast (lt_of_lt_of_le r.pos hle)
  have h_atom_eq : OriginalOuter.atom (r.out.combine ζ).w (r.out.combine ζ).x z =
      (∑ a : r.out.A, OriginalOuter.atom ζ.w ζ.x (z - r.out.x a)) / (r.S.card : ℝ) := by
    unfold OriginalOuter.atom Law.combine prodWeight
    simp only [Fintype.sum_prod_type]
    have hrew : ∀ a : r.out.A,
        (∑ b : ζ.A, if r.out.x a + ζ.x b = z then r.out.w a * ζ.w b else 0) =
        (1 / (r.S.card : ℝ)) * (∑ b : ζ.A, if ζ.x b = z - r.out.x a then ζ.w b else 0) := by
      intro a
      have hw_a : r.out.w a = 1 / (r.S.card : ℝ) := by
        change (1 : ℝ) / (Fintype.card r.S : ℝ) = 1 / (r.S.card : ℝ)
        rw [Fintype.card_coe]
      rw [mul_sum]
      apply sum_congr rfl
      intro b _
      have hiff : r.out.x a + ζ.x b = z ↔ ζ.x b = z - r.out.x a := by omega
      by_cases h' : ζ.x b = z - r.out.x a
      · have h : r.out.x a + ζ.x b = z := hiff.2 h'
        rw [ite_eq_left h, ite_eq_left h', hw_a]
      · have h : ¬ (r.out.x a + ζ.x b = z) := fun h => h' (hiff.1 h)
        rw [ite_eq_right h, ite_eq_right h', mul_zero]
    have hsplit : (∑ a : r.out.A, ∑ b : ζ.A, if r.out.x a + ζ.x b = z then r.out.w a * ζ.w b else 0) =
        (∑ a : r.out.A, (1 / (r.S.card : ℝ)) * (∑ b : ζ.A, if ζ.x b = z - r.out.x a then ζ.w b else 0)) :=
      sum_congr rfl (fun a _ => hrew a)
    rw [hsplit, ← mul_sum]
    ring
  rw [h_atom_eq]
  have hsum_le : (∑ a : r.out.A, OriginalOuter.atom ζ.w ζ.x (z - r.out.x a)) ≤
      ∑ i : Fin r.T, OriginalOuter.atom ζ.w ζ.x (z - r.sample i) := by
    change (∑ a : r.S, OriginalOuter.atom ζ.w ζ.x (z - r.sample a.val)) ≤ _
    have hmap : (∑ a : r.S, OriginalOuter.atom ζ.w ζ.x (z - r.sample a.val)) =
        ∑ i ∈ (univ : Finset r.S).image Subtype.val, OriginalOuter.atom ζ.w ζ.x (z - r.sample i) := by
      rw [sum_image (fun a _ b _ hab => Subtype.val_injective hab)]
    rw [hmap]
    apply sum_le_univ_sum_of_nonneg
    intro i
    unfold OriginalOuter.atom
    exact sum_nonneg (fun b _ => by split_ifs <;> [exact ζ.nonneg b; exact le_rfl])
  have hsum_T : (∑ i : Fin r.T, OriginalOuter.atom ζ.w ζ.x (z - r.sample i)) ≤ (r.T : ℝ) * b_cap := by
    rwa [div_le_iff₀ hTpos, mul_comm] at hpref
  calc
    (∑ a : r.out.A, OriginalOuter.atom ζ.w ζ.x (z - r.out.x a)) / (r.S.card : ℝ)
      ≤ ((r.T : ℝ) * b_cap) / (r.S.card : ℝ) := div_le_div_of_nonneg_right (hsum_le.trans hsum_T) hSpos.le
    _ = ((r.T : ℝ) / (r.S.card : ℝ)) * b_cap := by ring

/-- Full single-level existential construction of an actual `RetainedLevel (p.combine q)` on a route `P`,
using the first `2 * quota` proposals for the empirical checks (matching `ROLLING-POOLS.md` §4 verbatim),
and returning:
- the actual route action schedule `act`,
- the retained empirical level `r`,
- the **true** sampling gate position set `posSet` (`posSet.card = quota`, with exact equivalence
  `∀ k < cut, (act k).isSome = true ↔ pos + k ∈ posSet`),
- the exact ordinary unused loss `R_ord` summed over `historyOrdinary` (the non-sampled candidates). -/
theorem adaptive_step_exists_full {K : Type} [Field K] [CharZero K]
    {P : Route K} {n bound pos : ℕ} (valid : P.Valid bound n) (s : Reach P pos)
    (gate : ℕ → ℕ) (hg : StrictMono gate) (N cut quota : ℕ) (hcut : pos + cut ≤ n)
    (hgate : ∀ i < N, gate i < cut) (hquota : 0 < quota) (hN : 0 < N)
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
    (ζ : Law) (D_old δ_merge : ℝ) (hD_old_pos : 0 < D_old) (hδ_merge : 0 ≤ δ_merge)
    (hD_old : ∀ z, OriginalOuter.atom ζ.w ζ.x z ≤ D_old)
    (b₀ bmax b_mult : ℕ) (V : Finset ℤ)
    (δ s_cut η_freq : ℝ) (hδ : 0 ≤ δ) (hs_cut : 0 < s_cut) (hη_freq : 0 < η_freq)
    (Δ_pair : ℕ → ℝ) (hΔ_pair : ∀ T ∈ Icc quota (2 * quota), 0 ≤ Δ_pair T)
    (hprob :
      let M_pref := 2 * quota
      let η_emp :=
        (∑ c ∈ Icc b₀ bmax, (M_pref.choose (16 * c) : ℝ) * ((16 * c).choose c : ℝ) * ((c : ℝ) * cap) ^ (15 * c)) +
        (M_pref.choose (b_mult + 1) : ℝ) * cap ^ b_mult +
        (∑ T ∈ Icc quota (2 * quota), (4 * Real.exp (-(T : ℝ) * δ ^ 2 / 8)) / η_freq) +
        (∑ T ∈ Icc quota (2 * quota), (V.card : ℝ) * Real.exp (-(Δ_pair T) ^ 2 / (2 * (T : ℝ) * (b_mult : ℝ) ^ 2))) +
        (∑ T ∈ Icc quota (2 * quota), (V.card : ℝ) * Real.exp (-(T : ℝ) * δ_merge ^ 2 / (2 * D_old ^ 2)))
      Real.exp (-(quota : ℝ) ^ 2 / (8 * (N : ℝ))) +
      Real.exp (-(ε * (quota : ℝ) / 2) ^ 2 / (2 * (N : ℝ))) +
      (η_emp + (Real.exp (-Δw ^ 2 / (2 * (N : ℝ) * (B : ℝ) ^ 2)) +
        Real.exp (-Δr ^ 2 / (2 * (N : ℝ))))) < 1) :
    ∃ (act : ℕ → Option (ℕ × ℕ)) (r : RetainedLevel (p.combine q))
      (posSet : Finset ℕ) (R_ord : ℝ),
      let s' := replayPrefix valid s act cut hcut
      r.S.card = quota ∧
      r.T ≤ 2 * quota ∧
      r.eps ≤ ε ∧
      r.δ = δ ∧
      r.s = s_cut ∧
      r.η = η_freq ∧
      (0 ≤ R_ord ∧ R_ord ≤ (N : ℝ) * (B : ℝ) ∧
        R_ord ≤ ∑ k ∈ (range cut).filter (fun k => act k = none), routeOrdinaryLoss valid s act k) ∧
      (r.eps ≤ (C * α / Wold * (2 * (R_ord + Δw) + (N : ℝ) * (2 * s₀)) + Δr) / (quota : ℝ)) ∧
      (posSet.card = quota ∧
        (∀ u ∈ posSet, ∃ i < N, u = pos + gate i) ∧
        (∀ k < cut, (act k).isSome = true ↔ pos + k ∈ posSet)) ∧
      (∃ x_out : r.out.A → ℕ,
        (∀ a, r.out.x a = (x_out a : ℤ)) ∧
        (∀ a, x_out a ∈ s'.val ∧ 0 < x_out a ∧ x_out a ≤ 2 * M)) ∧
      (D ≤ (s'.val.filter fun a => M ≤ a).card) ∧
      (∀ i : Fin r.T, 0 < r.sample i ∧ r.sample i ≤ 2 * (M : ℤ)) ∧
      (∀ b, b₀ ≤ b → b ≤ bmax →
        ¬ ∃ J : Finset (Fin r.T), J.card = 16 * b ∧ (J.image r.sample).card ≤ b) ∧
      (∀ z : ℤ, OriginalOuter.atom r.out.w r.out.x z ≤ (b_mult : ℝ) / (quota : ℝ)) ∧
      (∀ z ∈ V,
        OriginalOuter.atom (prodWeight (prefixWeight : Fin r.T → ℝ) prefixWeight)
          (fun ab => r.sample ab.1 + r.sample ab.2) z ≤
          cap + (2 * Δ_pair r.T + (b_mult : ℝ)) / (r.T : ℝ) ^ 2) ∧
      (∀ z ∈ V,
        OriginalOuter.atom (r.out.combine ζ).w (r.out.combine ζ).x z ≤
          (1 + ε) * (cap + δ_merge)) ∧
      (∀ i : Fin r.T, ∃ ab : p.A × q.A, r.sample i = (p.combine q).x ab) := by
  classical
  let _ : MeasurableSpace p.A := ⊤
  let _ : MeasurableSingletonClass p.A := ⟨fun _ => trivial⟩
  let _ : MeasurableSpace q.A := ⊤
  let _ : MeasurableSingletonClass q.A := ⟨fun _ => trivial⟩
  let _ : MeasurableSpace ζ.A := ⊤
  let _ : MeasurableSingletonClass ζ.A := ⟨fun _ => trivial⟩
  let M_pref := 2 * quota
  let prefixes := Icc quota (2 * quota)
  have hpref : ∀ T ∈ prefixes, 0 < T ∧ T ≤ M_pref := by
    intro T hT
    obtain ⟨h1, h2⟩ := mem_Icc.1 hT
    exact ⟨by omega, h2⟩
  let Eocc : Set (Fin M_pref → p.A × q.A) := ⋃ c ∈ Icc b₀ bmax, {ω | ∃ J : Finset (Fin M_pref),
    J.card = 16 * c ∧ (J.image (fun i => (p.combine q).x (ω i))).card ≤ c}
  let Efreq : Set (Fin M_pref → p.A × q.A) := ⋃ T ∈ prefixes, {ω | ∃ ht : T ≤ M_pref,
    η_freq ≤ (volume.restrict (Set.Icc (0 : ℝ) 1)).real
      {t | δ ≤ ‖WeightedSinc.fourier (prefixWeight : Fin T → ℝ)
        (fun i => (p.combine q).x (ω (Fin.castLE ht i))) t -
          WeightedSinc.fourier (p.combine q).w (p.combine q).x t‖}}
  let Epair : Set (ℕ → p.A × q.A) := ⋃ T ∈ prefixes, ⋃ z ∈ V, {ω | (∑ i ∈ range T, (i : ℝ) * cap) + Δ_pair T ≤
    ∑ i ∈ range T, (noExcess (fun i ω => ω i) (p.combine q).x i (b_mult : ℝ)).indicator
      (fun ω => ∑ j ∈ range i, if (p.combine q).x (ω j) + (p.combine q).x (ω i) = z then (1 : ℝ) else 0) ω}
  let Emerge : Set (ℕ → p.A × q.A) :=
    (fun ω (i : Fin M_pref) => ω i.val) ⁻¹'
      (⋃ T ∈ prefixes, {ω | ∃ h : T ≤ M_pref, ∃ z ∈ V,
        cap + δ_merge ≤ (∑ i : Fin T, OriginalOuter.atom ζ.w ζ.x (z - (p.combine q).x (ω (Fin.castLE h i)))) / (T : ℝ)})
  let bad_base : Set (ℕ → p.A × q.A) :=
    ((fun ω (i : Fin M_pref) => ω i.val) ⁻¹' (Eocc ∪ multiplicityBad (p.combine q).x M_pref b_mult ∪ Efreq)) ∪ Epair
  let bad_emp : Set (ℕ → p.A × q.A) := bad_base ∪ Emerge
  have hbad_base := common_empirical_failure_bound (A := p.A × q.A)
    (p.combine q).w (p.combine q).x (p.combine q).nonneg (p.combine q).total
    cap hcap0 hcap M_pref b₀ bmax b_mult prefixes hpref V δ η_freq hδ hη_freq Δ_pair hΔ_pair
  have hbad_merge := common_merge_failure_bound (A := p.A × q.A) (B := ζ.A)
    (p.combine q).w (p.combine q).x ζ.w ζ.x cap D_old δ_merge
    (p.combine q).nonneg (p.combine q).total ζ.nonneg ζ.total
    hcap hD_old hD_old_pos hδ_merge M_pref prefixes hpref V
  have hbad_bound :
      (Measure.infinitePi (fun _ : ℕ => (lawPMF (prodWeight p.w q.w)
        (fun a => mul_nonneg (p.nonneg a.1) (q.nonneg a.2))
        (prodWeight_total p.w q.w p.total q.total)).toMeasure)).real bad_emp ≤
      (∑ c ∈ Icc b₀ bmax, (M_pref.choose (16 * c) : ℝ) * ((16 * c).choose c : ℝ) * ((c : ℝ) * cap) ^ (15 * c)) +
      (M_pref.choose (b_mult + 1) : ℝ) * cap ^ b_mult +
      (∑ T ∈ prefixes, (4 * Real.exp (-(T : ℝ) * δ ^ 2 / 8)) / η_freq) +
      (∑ T ∈ prefixes, (V.card : ℝ) * Real.exp (-(Δ_pair T) ^ 2 / (2 * (T : ℝ) * (b_mult : ℝ) ^ 2))) +
      (∑ T ∈ prefixes, (V.card : ℝ) * Real.exp (-(T : ℝ) * δ_merge ^ 2 / (2 * D_old ^ 2))) := by
    apply (measureReal_union_le bad_base Emerge).trans
    exact add_le_add hbad_base hbad_merge
  have hsmall₁' : ∀ U, U.card < D → setMass p.w (fun a => (xp a : ℤ)) U ≤ C * ((U.card : ℝ) + s₀) / Wold := by
    intro U hU
    have hfun : (fun a => (xp a : ℤ)) = p.x := funext (fun a => (hxp_eq a).symm)
    rw [hfun]; exact hsmall₁ U hU
  have hsmall₂' : ∀ U, U.card < D → setMass q.w (fun b => (yq b : ℤ)) U ≤ C * ((U.card : ℝ) + s₀) / Wold := by
    intro U hU
    have hfun : (fun b => (yq b : ℤ)) = q.x := funext (fun b => (hyq_eq b).symm)
    rw [hfun]; exact hsmall₂ U hU
  obtain ⟨ω, S, hcard, _, hlen, hS_img, hlt_eps, hle_2q, hnot_bad, hcharge, hpivots⟩ :=
    adaptive_level_complete valid s gate hg N cut quota hcut hgate hquota hN
      xp yq p.w q.w p.nonneg p.total q.nonneg q.total D M hM hcost hxp hyq
      C Wold s₀ hC hWold hs₀ hsmall₁' hsmall₂' B hfee α ε Δw Δr
      hα0 hα1 hα hε0 hε1 hΔw hΔr hcrude bad_emp _ hbad_bound hprob
  let x' := fun a : p.A × q.A => xp a.1
  let y' := fun a : p.A × q.A => yq a.2
  let allowed := adaptiveAllowed valid s gate x' y'
  let cost := adaptiveCost valid s gate x' y'
  let h := historyAt quota allowed N ω
  change h.proposals.length = quota + h.rejected at hlen
  change (h.proposals.length : ℝ) < (1 + ε) * (quota : ℝ) at hlt_eps
  have hT_mem : h.proposals.length ∈ prefixes := mem_Icc.2 ⟨by omega, hle_2q⟩
  have hT_le_M : h.proposals.length ≤ M_pref := hle_2q
  have hT_pos : 0 < h.proposals.length := (hpref h.proposals.length hT_mem).1
  have hnot_base : ω.2 ∉ bad_base := fun hm => hnot_bad (Or.inl hm)
  have hnot_merge : ω.2 ∉ Emerge := fun hm => hnot_bad (Or.inr hm)
  have hnot_pre : (fun i : Fin M_pref => ω.2 i.val) ∉ Eocc ∪ multiplicityBad (p.combine q).x M_pref b_mult ∪ Efreq :=
    fun hm => hnot_base (Or.inl hm)
  have hnot_pair : ω.2 ∉ Epair := fun hm => hnot_base (Or.inr hm)
  have hnot_occ : (fun i : Fin M_pref => ω.2 i.val) ∉ Eocc := fun hm => hnot_pre (Or.inl (Or.inl hm))
  have hnot_mult : (fun i : Fin M_pref => ω.2 i.val) ∉ multiplicityBad (p.combine q).x M_pref b_mult :=
    fun hm => hnot_pre (Or.inl (Or.inr hm))
  have hnot_freq_M : (fun i : Fin M_pref => ω.2 i.val) ∉ Efreq := fun hm => hnot_pre (Or.inr hm)
  have hnot_freq : ω.2 ∉ frequencyBad (p.combine q) prefixes δ η_freq := by
    intro hm
    obtain ⟨T, hT, hbad⟩ := Set.mem_iUnion₂.1 hm
    apply hnot_freq_M
    exact Set.mem_iUnion.2 ⟨T, Set.mem_iUnion.2 ⟨hT, (hpref T hT).2, hbad⟩⟩
  have hSpos : 0 < S.card := by omega
  have hT_eq : h.proposals.length = S.card + h.rejected := by omega
  let r : RetainedLevel (p.combine q) :=
    retainedLevelOfSuccess (p.combine q) ω.2 h.proposals.length S hSpos h.rejected
      hT_eq prefixes hT_mem δ s_cut η_freq hδ hs_cut hnot_freq
  let act := globalHistoryAction gate h x' y'
  let R_ord : ℝ := ∑ i ∈ historyOrdinary quota allowed ω N, cost (historyAt quota allowed i ω)
  let sampledIdx : Finset ℕ := (range N).filter (fun i => historySampled quota allowed ω i)
  let posSet : Finset ℕ := sampledIdx.image (fun i => pos + gate i)
  -- Exact equivalence between sampledIdx and h.retained via rawCoinCount ω.1
  have hret_eq_img : sampledIdx.image (rawCoinCount ω.1) = h.retained := by
    ext j
    simp only [mem_image, sampledIdx, mem_filter, mem_range]
    change (∃ a, (a < N ∧ historySampled quota allowed ω a) ∧ rawCoinCount ω.1 a = j) ↔
      j ∈ (revealHistory quota allowed ω.1 ω.2 N).retained
    rw [retained_iff_accepted_event]
    constructor
    · rintro ⟨i, ⟨hi, hs⟩, hrc⟩; exact ⟨i, hi, hs, hrc⟩
    · rintro ⟨i, hi, hs, hrc⟩; exact ⟨i, ⟨hi, hs⟩, hrc⟩
  have hsampled_card : sampledIdx.card = quota := by
    have hinj : Set.InjOn (rawCoinCount ω.1) sampledIdx := by
      intro i hi j hj heq
      have hci : ω.1 i = true := (mem_filter.1 hi).2.2.1
      have hcj : ω.1 j = true := (mem_filter.1 hj).2.2.1
      exact rawCoinCount_true_injective ω.1 hci hcj heq
    have h1 : (sampledIdx.image (rawCoinCount ω.1)).card = sampledIdx.card :=
      card_image_of_injOn hinj
    have h2 : h.retained.card = quota := by
      change (historyAt quota allowed N ω).retained.card = quota
      rw [← hS_img, card_image_of_injective _ Fin.val_injective, hcard]
    rw [← h1, hret_eq_img, h2]
  have hposSet_card : posSet.card = quota := by
    rw [card_image_of_injective _ (fun a b hab => hg.injective (Nat.add_left_cancel hab)), hsampled_card]
  have hposSet_mem : ∀ u ∈ posSet, ∃ i < N, u = pos + gate i := by
    intro u hu
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hu
    exact ⟨i, mem_range.1 (mem_filter.1 hi).1, rfl⟩
  have hact_iff : ∀ k < cut, (act k).isSome = true ↔ pos + k ∈ posSet := by
    intro k _hk
    constructor
    · intro hsome
      dsimp only [act, globalHistoryAction] at hsome
      split_ifs at hsome with hex
      · set i := Classical.choose hex
        have hgi : gate i = k := Classical.choose_spec hex
        have hi_lt : i < N := by
          by_contra hge
          have hlen_c : h.coins.length = N := (revealed_lengths quota allowed ω.1 ω.2 N).1
          have hnone : h.coins[i]? = none := List.getElem?_eq_none (by omega)
          dsimp only [historyAction] at hsome
          rw [hnone] at hsome
          simp at hsome
        have hact_i := actual_history_action quota allowed ω.1 ω.2 x' y' N i hi_lt
        change (historyAction (revealHistory quota allowed ω.1 ω.2 N) x' y' i).isSome = true at hsome
        rw [hact_i] at hsome
        by_cases hacc : acceptedEvent quota allowed ω.1 ω.2 i
        · refine mem_image.2 ⟨i, mem_filter.2 ⟨mem_range.2 hi_lt, hacc⟩, ?_⟩
          rw [hgi]
        · simp [hacc] at hsome
      · simp at hsome
    · intro hmem
      obtain ⟨i, hi, heq_pos⟩ := mem_image.1 hmem
      have hgi : gate i = k := Nat.add_left_cancel heq_pos
      have hi_lt : i < N := mem_range.1 (mem_filter.1 hi).1
      have hacc : acceptedEvent quota allowed ω.1 ω.2 i := (mem_filter.1 hi).2
      rw [← hgi]
      dsimp only [act]
      rw [globalHistoryAction_at gate hg h x' y' i]
      change (historyAction (revealHistory quota allowed ω.1 ω.2 N) x' y' i).isSome = true
      rw [actual_history_action quota allowed ω.1 ω.2 x' y' N i hi_lt]
      simp [hacc]
  have hR_ord_nn : 0 ≤ R_ord := by
    apply sum_nonneg
    intro i _
    dsimp only [cost, adaptiveCost]
    split_ifs <;> positivity
  have hR_ord_le : R_ord ≤ (N : ℝ) * (B : ℝ) := by
    have hterm : ∀ i ∈ historyOrdinary quota allowed ω N, cost (historyAt quota allowed i ω) ≤ (B : ℝ) := by
      intro i _
      dsimp only [cost, adaptiveCost]
      split_ifs with H
      · have hle : P.loss ⊤ (pos + gate (historyAt quota allowed i ω).coins.length) -
            charge (replayPrefix valid s (globalHistoryAction gate (historyAt quota allowed i ω) x' y')
              (gate (historyAt quota allowed i ω).coins.length) H.le).val
              (choose_gate_plan valid H (replayPrefix valid s (globalHistoryAction gate (historyAt quota allowed i ω) x' y')
                (gate (historyAt quota allowed i ω).coins.length) H.le).property).a
              (choose_gate_plan valid H (replayPrefix valid s (globalHistoryAction gate (historyAt quota allowed i ω) x' y')
                (gate (historyAt quota allowed i ω).coins.length) H.le).property).b
              (choose_gate_plan valid H (replayPrefix valid s (globalHistoryAction gate (historyAt quota allowed i ω) x' y')
                (gate (historyAt quota allowed i ω).coins.length) H.le).property).z ≤
            P.loss ⊤ (pos + gate (historyAt quota allowed i ω).coins.length) := Nat.sub_le _ _
        exact (Nat.cast_le.2 hle).trans (hfee _ H)
      · exact B.coe_nonneg
    calc
      R_ord ≤ ∑ _ ∈ historyOrdinary quota allowed ω N, (B : ℝ) := sum_le_sum hterm
      _ = ((historyOrdinary quota allowed ω N).card : ℝ) * (B : ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (B : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ B.coe_nonneg
        have hsub : historyOrdinary quota allowed ω N ⊆ range N := filter_subset _ _
        exact_mod_cast (card_le_card hsub).trans (by rw [card_range])
  have hR_ord_route : R_ord ≤ ∑ k ∈ (range cut).filter (fun k => act k = none),
      routeOrdinaryLoss valid s act k := by
    have hcost_eq : ∀ i ∈ historyOrdinary quota allowed ω N,
        cost (historyAt quota allowed i ω) = routeOrdinaryLoss valid s act (gate i) := by
      intro i hi
      have hi_lt : i < N := mem_range.1 (mem_filter.1 hi).1
      have hlen_i : (historyAt quota allowed i ω).coins.length = i :=
        (revealed_lengths quota allowed ω.1 ω.2 i).1
      dsimp only [cost, adaptiveCost, routeOrdinaryLoss]
      have hgen : ∀ (m : ℕ), m = i →
          (if H : pos + gate m < n then
            let q0 := replayPrefix valid s (globalHistoryAction gate (historyAt quota allowed i ω) x' y') (gate m) H.le
            let gp := choose_gate_plan valid H q0.property
            ((P.loss ⊤ (pos + gate m) - charge q0.val gp.a gp.b gp.z : ℕ) : ℝ)
          else 0) =
          (if hk : pos + gate i < n then
            let q1 := replayPrefix valid s act (gate i) hk.le
            let gp := choose_gate_plan valid hk q1.property
            ((P.loss ⊤ (pos + gate i) - charge q1.val gp.a gp.b gp.z : ℕ) : ℝ)
          else 0) := by
        intro m hm
        subst m
        split_ifs with H
        · have hfr := adaptive_state_frozen valid s gate hg quota allowed ω.1 ω.2 x' y' N i hi_lt.le H.le
          dsimp only [act, h, historyAt]
          rw [hfr]
        · rfl
      exact hgen _ hlen_i
    have hsub_img : (historyOrdinary quota allowed ω N).image gate ⊆
        (range cut).filter (fun k => act k = none) := by
      intro k hk
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hk
      have hi_lt : i < N := mem_range.1 (mem_filter.1 hi).1
      have hnot_samp : ¬ historySampled quota allowed ω i := (mem_filter.1 hi).2
      have hgk : gate i < cut := hgate i hi_lt
      refine mem_filter.2 ⟨mem_range.2 hgk, ?_⟩
      cases hopt : act (gate i) with
      | none => rfl
      | some xy =>
        have hsome : (act (gate i)).isSome = true := by simp [hopt]
        have hmem_pos : pos + gate i ∈ posSet := (hact_iff (gate i) hgk).1 hsome
        obtain ⟨j, hj, heq⟩ := mem_image.1 hmem_pos
        have hij : j = i := hg.injective (Nat.add_left_cancel heq)
        subst hij
        exact absurd (mem_filter.1 hj).2 hnot_samp
    calc
      R_ord = ∑ i ∈ historyOrdinary quota allowed ω N, routeOrdinaryLoss valid s act (gate i) :=
        sum_congr rfl hcost_eq
      _ = ∑ k ∈ (historyOrdinary quota allowed ω N).image gate, routeOrdinaryLoss valid s act k :=
        (sum_image (fun a _ b _ hab => hg.injective hab)).symm
      _ ≤ ∑ k ∈ (range cut).filter (fun k => act k = none), routeOrdinaryLoss valid s act k :=
        sum_le_sum_of_subset_of_nonneg hsub_img (fun k _ _ => routeOrdinaryLoss_nonneg valid s act k)
  have hq_pos_R : (0 : ℝ) < (quota : ℝ) := by exact_mod_cast hquota
  refine ⟨act, r, posSet, R_ord, hcard, hle_2q, ?_, rfl, rfl, rfl,
    ⟨hR_ord_nn, hR_ord_le, hR_ord_route⟩, ?_, ⟨hposSet_card, hposSet_mem, hact_iff⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- r.eps ≤ ε
    unfold RetainedLevel.eps
    have hq_pos : (0 : ℝ) < (r.S.card : ℝ) := by exact_mod_cast hSpos
    rw [div_le_iff₀ hq_pos]
    have hlen_R : (h.proposals.length : ℝ) = (quota : ℝ) + (h.rejected : ℝ) := by exact_mod_cast hlen
    have hcard_R : (r.S.card : ℝ) = (quota : ℝ) := by exact_mod_cast hcard
    change (h.rejected : ℝ) ≤ ε * (r.S.card : ℝ)
    rw [hcard_R]
    linarith [show (1 + ε) * (quota : ℝ) = (quota : ℝ) + ε * (quota : ℝ) by ring]
  · -- exact r.eps bound in terms of R_ord
    have hrS : r.S.card = quota := hcard
    unfold RetainedLevel.eps
    change (h.rejected : ℝ) / (r.S.card : ℝ) ≤ _
    rw [hrS]
    exact div_le_div_of_nonneg_right hcharge hq_pos_R.le
  · -- x_out in s'.val, positive, ≤ 2*M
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
  · -- D ≤ (s'.val.filter (M ≤ ·)).card
    have hmono_cut : s.val ⊆ (replayPrefix valid s act cut hcut).val := by
      have H : ∀ k (hk : pos + k ≤ n), s.val ⊆ (replayPrefix valid s act k hk).val := by
        intro k hk
        induction k with
        | zero => exact Subset.rfl
        | succ k ih => exact (ih (by omega)).trans (replayPrefix_mono valid s act k hk)
      exact H cut hcut
    exact hM.trans (card_le_card (filter_subset_filter _ hmono_cut))
  · -- sample range 0 < r.sample i ≤ 2 * M
    intro i
    change 0 < (p.combine q).x (ω.2 i.val) ∧ (p.combine q).x (ω.2 i.val) ≤ 2 * (M : ℤ)
    simp only [Law.combine, hxp_eq, hyq_eq]
    have h1 := (hxp (ω.2 i.val).1).2
    have h2 := (hyq (ω.2 i.val).2).2
    omega
  · -- occupancy check on r.sample
    intro b hb0 hbmax
    have hgoodM : ¬ ∃ J : Finset (Fin M_pref), J.card = 16 * b ∧
        (J.image (fun i => (p.combine q).x (ω.2 i.val))).card ≤ b := by
      intro H
      apply hnot_occ
      exact Set.mem_iUnion.2 ⟨b, Set.mem_iUnion.2 ⟨mem_Icc.2 ⟨hb0, hbmax⟩, H⟩⟩
    exact occupancy_prefix_restrict h.proposals.length M_pref hT_le_M (fun i => (p.combine q).x (ω.2 i)) b hgoodM
  · -- pointwise atom bound on r.out from multiplicity check
    have hrS : r.S.card = quota := hcard
    have hT_le_M' : r.T ≤ M_pref := hT_le_M
    have hmult_M : ∀ z' : ℤ, ((univ.filter fun i : Fin r.T => r.sample i = z').card : ℝ) ≤ (b_mult : ℝ) := by
      intro z'
      have hcard_le : (univ.filter fun i : Fin r.T => r.sample i = z').card ≤ b_mult := by
        by_contra! hgt
        obtain ⟨S', hS'_sub, hS'_card⟩ := exists_subset_card_eq (show b_mult + 1 ≤ (univ.filter fun i : Fin r.T => r.sample i = z').card by omega)
        apply hnot_mult
        let emb : Fin r.T → Fin M_pref := Fin.castLE hT_le_M'
        have hemb : Function.Injective emb := Fin.castLE_injective hT_le_M'
        refine ⟨S'.image emb, ?_, z', ?_⟩
        · rw [card_image_of_injective S' hemb, hS'_card]
        · intro j hj
          obtain ⟨i, hi, rfl⟩ := mem_image.1 hj
          exact (mem_filter.1 (hS'_sub hi)).2
      exact_mod_cast hcard_le
    intro z
    have hout_z := out_atom_le_of_mult r b_mult hmult_M z
    rwa [hrS] at hout_z
  · -- empirical pair self-convolution check on r.sample
    intro z hz
    have hmult := multiplicity_good_count (p.combine q).x ω.2 M_pref b_mult hnot_mult
    have hpair_le : (∑ i ∈ range h.proposals.length,
        (noExcess (fun i ω => ω i) (p.combine q).x i (b_mult : ℝ)).indicator
          (fun ω => ∑ j ∈ range i, if (p.combine q).x (ω j) + (p.combine q).x (ω i) = z then (1 : ℝ) else 0) ω.2) ≤
        (∑ i ∈ range h.proposals.length, (i : ℝ) * cap) + Δ_pair h.proposals.length := by
      by_contra! hgt
      apply hnot_pair
      exact Set.mem_iUnion.2 ⟨h.proposals.length, Set.mem_iUnion.2 ⟨hT_mem,
        Set.mem_iUnion.2 ⟨z, Set.mem_iUnion.2 ⟨hz, hgt.le⟩⟩⟩⟩
    exact empirical_prefix_pair_from_checks (p.combine q).x ω.2 M_pref h.proposals.length hT_le_M hT_pos
      z cap (Δ_pair h.proposals.length) (b_mult : ℝ) hcap0 (Nat.cast_nonneg b_mult) hmult hpair_le
  · -- §4 merge cross-convolution bound on r.out.combine ζ
    intro z hz
    have hpref_le : (∑ i : Fin r.T, OriginalOuter.atom ζ.w ζ.x (z - r.sample i)) / (r.T : ℝ) ≤ cap + δ_merge := by
      by_contra! hgt
      apply hnot_merge
      exact Set.mem_iUnion.2 ⟨h.proposals.length, Set.mem_iUnion.2 ⟨hT_mem, hT_le_M, z, hz, hgt.le⟩⟩
    have hout := out_combine_zeta_atom_le r ζ (cap + δ_merge) z hpref_le
    have hrS : r.S.card = quota := hcard
    have hratio : (r.T : ℝ) / (r.S.card : ℝ) ≤ 1 + ε := by
      change (h.proposals.length : ℝ) / (r.S.card : ℝ) ≤ 1 + ε
      rw [hrS, div_le_iff₀ hq_pos_R]
      exact hlt_eps.le
    exact hout.trans (mul_le_mul_of_nonneg_right hratio (add_nonneg hcap0 hδ_merge))
  · exact fun i => ⟨ω.2 i.val, rfl⟩

end
end MultiplicationBudget.RollingFourier

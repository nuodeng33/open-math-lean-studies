module

public import O5NativeUnconditionalEndpoints
public import O5OriginalEdgeCases

@[expose] public section

/-! Explicit deterministic and finite-time manuscript endpoints, using
the same already-proved native analytic donor and physical proof chain. -/
open Filter MeasureTheory Set MAIS.Decay MAIS.O5Regular MAIS.O5SlopeCoordinates
  MAIS.SelectionRadial MAIS.SelectionPositiveBarrier MAIS.SelectionNonzeroLimit
  MAIS.SelectionLaw MAIS.SelectionAllOff MAIS.SelectionNonDirac
open scoped Topology NNReal ENNReal MatrixGroups

namespace MAIS.O5OriginalStatements
noncomputable section
variable {I G : Type} [Group G] [Fintype G] [Fintype I]

def NormalizedTerminal (V : ℝ → LogitTable G) : Prop :=
  (∀ᶠ t in atTop, V t = 0) ∨
    ∃ L, logitNorm L = 1 ∧ Tendsto (fun t => normalize (V t)) atTop (𝓝 L)

theorem normalized_of_positive_profile {V : ℝ → LogitTable G} {a : ℝ → ℝ}
    {L : LogitTable G} (ha : ∀ᶠ t in atTop, 0 < a t) (hL : L ≠ 0)
    (ht : Tendsto (fun t => a t • V t) atTop (𝓝 L)) : NormalizedTerminal V := by
  refine Or.inr ⟨normalize L, logitNorm_normalize hL, ?_⟩
  refine ((continuousAt_normalize hL).tendsto.comp ht).congr' ?_
  exact ha.mono fun t h => normalized_pos_smul h (V t)

theorem original_relu_terminal {rate : ℝ} (hr : 0 < rate) {p v : ℝ → Params I G}
    (h : Traj rate p v) : HasTerminalLogits p :=
  MAIS.O5ReluSelection.terminal_relu_of_analytic_slope rate p v hr
    (finite_dimensional_local_slope_of_euclidean exactEuclideanAnalyticSlope) h

theorem original_relu_normalized_terminal {rate : ℝ} (hr : 0 < rate) {p v : ℝ → Params I G}
    (h : Traj rate p v) : NormalizedTerminal (centeredLogits ∘ p) := by
  rcases original_relu_terminal hr h with h0 | ⟨a,L,ha,hL,ht⟩
  · exact Or.inl h0
  · exact normalized_of_positive_profile ha hL ht

variable [DecidableEq G]

theorem original_square_normalized_terminal {rate : ℝ} (hr : 0 < rate)
    {p v : ℝ → Params I G} (h : QuadraticIntegralPath rate p v) :
    NormalizedTerminal (quadraticCentered ∘ p) := by
  classical
  obtain ⟨q,hq⟩ := quadratic_integral_parameter_limit_of_analytic_slope
    (finite_dimensional_local_slope_of_euclidean exactEuclideanAnalyticSlope _) hr h
  let hp := quadratic_path_of_integral_path h
  by_cases hq0 : q = 0
  · have h0 := hq0 ▸ hq
    let a := 2*rate
    let s : ℝ → ℝ := fun t => Real.exp (-a*t)
    let z := quadraticInverseParams a p
    have ha : 0 < a := by dsimp [a]; positivity
    have hs (t : ℝ) : 0 < s t := Real.exp_pos _
    have hc (t : ℝ) : quadraticInverseTime a (s t) = t := by
      simp only [s,quadraticInverseTime,Real.log_exp,neg_mul,neg_neg]
      field_simp
    have hpar (t : ℝ) : z (s t) = (s t)⁻¹ • p t := by simp [z,quadraticInverseParams,hc]
    have hs0 : Tendsto s atTop (𝓝[>] (0:ℝ)) :=
      tendsto_inf.mpr ⟨MAIS.O5SmallFlow.exp_neg_tendsto ha,
        tendsto_principal.mpr (Eventually.of_forall hs)⟩
    rcases inverse_profile_dichotomy hr hp h0 with hz | ⟨n,U,hU,hlim⟩
    · refine Or.inl ?_
      filter_upwards [hs0.eventually hz] with t ht
      change quadraticCentered (z (s t)) = 0 at ht
      rw [hpar,quadraticCentered_smul,smul_eq_zero] at ht
      exact ht.resolve_left (pow_ne_zero _ (inv_ne_zero (hs t).ne'))
    · let U' : LogitTable G := fun j k l => U (j,k,l)
      have hU' : U' ≠ 0 := by
        intro h'
        exact hU (funext fun ⟨j,k,l⟩ => congrFun (congrFun (congrFun h' j) k) l)
      let c : ℝ → ℝ := fun t => ((s t)^n)⁻¹ * ((s t)⁻¹)^3
      refine normalized_of_positive_profile (a:=c)
        (.of_forall fun t => mul_pos (inv_pos.mpr (pow_pos (hs t) n)) (pow_pos (inv_pos.mpr (hs t)) 3)) hU' ?_
      refine tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun k => tendsto_pi_nhds.mpr fun l => ?_
      have hf := (tendsto_pi_nhds.mp (hlim.comp hs0)) (j,k,l)
      refine hf.congr fun t => ?_
      change quadraticCentered (z (s t)) j k l / (s t)^n =
        (c t • quadraticCentered (p t)) j k l
      rw [hpar,quadraticCentered_smul]
      simp only [c,Pi.smul_apply,smul_eq_mul]
      ring
  · have hcrit := quadratic_critical_of_parameter_limit hp hq
    refine normalized_of_positive_profile (a:=fun _ => 1) (.of_forall fun _ => one_pos)
      (nonzero_quadratic_critical_logits hr hq0 hcrit) ?_
    simpa only [one_smul, Function.comp_def] using continuous_quadraticCentered.continuousAt.tendsto.comp hq

variable [Nontrivial G] [Nonempty I]

theorem original_relu_ae_key_stabilization {τ : ℝ≥0} {rate : ℝ} (hr : 0 < rate)
    (p v : Seed I G → ℝ → Params I G) (hm : ∀ t, Measurable (fun s => p s t))
    (h : ∀ s, Traj rate (p s) (v s)) :
    ∃ (L : Seed I G → Key G → ℝ) (E : Set ℝ), E.Countable ∧
      (∀ s k, Tendsto (fun t => weight G (p s t) k) atTop (𝓝 (L s k))) ∧
      ∀ ε ∉ E, ∀ᵐ s ∂(SelectionAllOff.law τ),
        ∀ᶠ t in atTop, keySet ε (fun x => weight G (p x t)) s = keySet ε L s := by
  let μ := SelectionAllOff.law (I:=I) (G:=G) τ
  haveI : IsProbabilityMeasure μ :=
    inferInstanceAs (IsProbabilityMeasure (MAIS.SelectionGaussianSupport.iidGaussian (Fin 3 × I × G) τ))
  choose L hL using fun s => terminal_weight_limit (original_relu_terminal hr (h s))
  have hw (t : ℝ) (k : Key G) := (measurable_weight (I:=I) k).comp (hm t)
  have hLm := measurable_limit hw hL
  let E := exceptionalThresholds μ L
  refine ⟨L,E,countable_exceptionalThresholds μ hLm,hL,?_⟩
  intro ε hε
  have hne : ∀ᵐ x ∂μ, ∀ k, L x k ≠ ε := ae_all_iff.mpr fun k => by
    rw [ae_iff]
    have h0 : μ {x | L x k = ε} = 0 := by
      apply nonpos_iff_eq_zero.mp
      exact not_lt.mp (fun hp => hε (mem_iUnion.mpr ⟨k,hp⟩))
    simpa only [not_not] using h0
  filter_upwards [hne] with s hs
  exact MAIS.SelectionEndpoint.eventually_keySet_eq (fun t => weight G (p s t)) (L s) ε (hL s) hs

theorem original_relu_empty_bounds_all_times {τ : ℝ≥0} (hτ : 0 < τ)
    {rate ε : ℝ} (hr : 0 < rate) (he : 0 < ε)
    (hsmall : ε * (∑ j : Species G, (dim G j.val : ℝ)) < min rate (κ G / 2))
    (p v : Seed I G → ℝ → Params I G)
    (hm : ∀ t, Measurable (fun s => p s t))
    (h : ∀ s, p s 0 = init s ∧ Traj rate (p s) (v s))
    {t : ℝ} (ht : 0 ≤ t) :
    let μ := SelectionAllOff.law (I:=I) (G:=G) τ
    let ν := SelectionLaw.law μ ε (fun x => weight G (p x t))
    0 < MAIS.SelectionGaussianQuantitative.p1 I G τ ∧
      ((2:ℝ≥0∞)⁻¹)^(2 * Fintype.card I * Fintype.card G) ≤ ν {∅} ∧
      ν {∅} ≤ 1 - ENNReal.ofReal (MAIS.SelectionGaussianQuantitative.p1 I G τ) := by
  let μ := SelectionAllOff.law (I:=I) (G:=G) τ
  let w := fun x => weight G (p x t)
  let ν := SelectionLaw.law μ ε w
  let A : Set (Set (Key G)) := {∅}
  haveI : IsProbabilityMeasure μ :=
    inferInstanceAs (IsProbabilityMeasure (MAIS.SelectionGaussianSupport.iidGaussian (Fin 3 × I × G) τ))
  have hw := measurable_keySet ε (fun k => (measurable_weight (I:=I) k).comp (hm t))
  haveI : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hw.aemeasurable).2 inferInstance
  have hA : MeasurableSet A := measurableSet_singleton _
  have hLo : ((2:ℝ≥0∞)⁻¹)^(2 * Fintype.card I * Fintype.card G) ≤ ν A := by
    rw [show ν A = μ (keySet ε w ⁻¹' A) from Measure.map_apply hw hA]
    exact empty_probability hτ Subtype.val (labelOf G) he ht p v (fun s _ => by
      obtain ⟨h0,hp,_,hf,hI⟩ := h s
      exact ⟨h0,hp,hf,fun u hu => hI 0 u le_rfl hu⟩)
  let a := min rate (κ G / 2)
  have ha : 0 < a := lt_min hr (half_pos (κ_pos G))
  obtain ⟨hp1,hB⟩ := MAIS.SelectionGaussianQuantitative.quantitative_nonempty
    hτ Subtype.val (labelOf G) (fun j : Species G => dim G j.val) (χ_identity G)
    ha (min_le_left _ _) (min_le_right _ _) he hsmall p v (fun s _ => h s) ht
  have hHi : ENNReal.ofReal (MAIS.SelectionGaussianQuantitative.p1 I G τ) ≤ ν Aᶜ := by
    rw [show ν Aᶜ = μ (keySet ε w ⁻¹' Aᶜ) from Measure.map_apply hw hA.compl]
    exact hB
  refine ⟨hp1,hLo,ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top ?_⟩
  exact (add_le_add_right hHi _).trans ((measure_add_measure_compl hA).trans measure_univ).le

#print axioms original_relu_terminal
#print axioms original_relu_normalized_terminal
#print axioms original_square_normalized_terminal
#print axioms original_relu_ae_key_stabilization
#print axioms original_relu_empty_bounds_all_times
end
end MAIS.O5OriginalStatements

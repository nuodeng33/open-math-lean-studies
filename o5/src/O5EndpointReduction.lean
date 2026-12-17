module

public import O5Dissipation
public import O5TerminalTransfer
public import MAISSelectionBaselineCollapse

@[expose] public section

/-! Physical-model transfer: the baseline-or-below split for the compact
trajectory, the genuine nonzero critical endpoint whenever finite length
has been proved, and the original quantitative bounds on the same
real-time limiting law. This does not prove that every trajectory has
finite length or that all zero-endpoint logits have a terminal profile. -/
open Filter Set Topology MeasureTheory MAIS.SelectionRadial MAIS.SelectionPositiveBarrier
  MAIS.SelectionCriticalLimit MAIS.SelectionBaselineCollapse MAIS.SelectionNonDirac
open scoped NNReal ENNReal
namespace MAIS.O5Regular
noncomputable section
variable {G I : Type} [Group G] [Fintype G] [Fintype I]

theorem collapse_or_below_baseline {rate : ℝ} {p v : ℝ → Params I G}
    (h : Traj rate p v) (hr : 0 < rate) :
    Tendsto p atTop (𝓝 0) ∨
      ∃ t, 0 ≤ t ∧ objective rate (p t) < objective rate (0 : Params I G) := by
  by_cases hB : ∀ t ≥ 0, objective rate (0 : Params I G) ≤ objective rate (p t)
  · exact Or.inl (tendsto_zero_of_baseline_bound rate 0 p v h.1 h.2.1 h.2.2.1 h.2.2.2 hr hB)
  · exact Or.inr (by push_neg at hB; exact hB)

theorem nonzero_endpoint_of_finite_length {rate : ℝ} {p v : ℝ → Params I G}
    (h : Traj rate p v) (hr : 0 < rate) (hL1 : IntegrableOn v (Ioi 0))
    {T : ℝ} (hT : 0 ≤ T) (hB : objective rate (p T) < objective rate (0 : Params I G)) :
    ∃ p₀, p₀ ≠ 0 ∧ 0 ∈ clarke rate p₀ ∧ Tendsto p atTop (𝓝 p₀) ∧ HasTerminalLogits p := by
  let p₀ := p 0 + ∫ t in Ioi 0, v t
  have hp : Tendsto p atTop (𝓝 p₀) := MAIS.O5Terminal.terminal_of_velocity_L1 h hL1
  have heA := objective_antitone_of_integral_velocity rate 0 p v h.1 h.2.1 h.2.2.1 h.2.2.2
  have hLower : objective rate p₀ ≤ objective rate (p T) := by
    refine le_of_tendsto ((MAIS.SelectionEnergy.continuous_objective rate).tendsto p₀ |>.comp hp) ?_
    filter_upwards [eventually_ge_atTop T] with t ht
    exact heA hT (hT.trans ht) ht
  have hn : p₀ ≠ 0 := by
    intro he
    exact (hLower.trans_lt hB).ne (congrArg (objective rate) he)
  have hcrit := critical_of_tendsto_of_integral_velocity rate 0 p v
    h.1 h.2.1 h.2.2.1 h.2.2.2 hr.le hp
  exact ⟨p₀,hn,hcrit,hp,terminal_nonzero_parameter hr hn hcrit hp⟩

variable [DecidableEq G] [Nontrivial G] [Nonempty I]

theorem gaussian_real_time_law_quantitative {τ : ℝ≥0} (hτ : 0 < τ)
    {rate : ℝ} (hr : 0 < rate)
    (p v : MAIS.SelectionAllOff.Seed I G → ℝ → Params I G)
    (hm : ∀ t, Measurable (fun s => p s t))
    (htraj : ∀ s, p s 0 = MAIS.SelectionAllOff.init s ∧ Traj rate (p s) (v s))
    (hterm : ∀ s, HasTerminalLogits (p s)) :
    ∃ (limit : MAIS.SelectionAllOff.Seed I G → Key G → ℝ) (exceptions : Set ℝ),
      exceptions.Countable ∧
      (∀ ε ∉ exceptions, IsProbabilityMeasure (MAIS.SelectionLaw.law
        (MAIS.SelectionAllOff.law τ) ε limit) ∧
        ∀ event, Tendsto (fun t : ℝ => MAIS.SelectionLaw.law (MAIS.SelectionAllOff.law τ) ε
          (fun x => weight G (p x t)) event) atTop
          (𝓝 (MAIS.SelectionLaw.law (MAIS.SelectionAllOff.law τ) ε limit event))) ∧
      ∀ ε ∉ exceptions, 0 < ε →
        ε * (∑ j : Species G, (dim G j.val : ℝ)) < min rate (κ G / 2) →
        0 < MAIS.SelectionGaussianQuantitative.p1 I G τ ∧
        ((2:ℝ≥0∞)⁻¹)^(2 * Fintype.card I * Fintype.card G) ≤
          MAIS.SelectionLaw.law (MAIS.SelectionAllOff.law τ) ε limit {∅} ∧
        MAIS.SelectionLaw.law (MAIS.SelectionAllOff.law τ) ε limit {∅} ≤
          1 - ENNReal.ofReal (MAIS.SelectionGaussianQuantitative.p1 I G τ) ∧
        ∀ S : Set (Key G), MAIS.SelectionLaw.law (MAIS.SelectionAllOff.law τ) ε limit ≠
          Measure.dirac S := by
  let μ := MAIS.SelectionAllOff.law (I:=I) (G:=G) τ
  haveI : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (MAIS.SelectionGaussianSupport.iidGaussian (Fin 3 × I × G) τ))
  choose L hL using fun s => terminal_weight_limit (hterm s)
  have hw (t : ℝ) (k : Key G) := (measurable_weight (I:=I) k).comp (hm t)
  have hLm := MAIS.SelectionLaw.measurable_limit hw hL
  let exc := MAIS.SelectionLaw.exceptionalThresholds μ L
  refine ⟨L,exc,MAIS.SelectionLaw.countable_exceptionalThresholds μ hLm,?_,?_⟩
  · intro ε hε
    exact ⟨(Measure.isProbabilityMeasure_map_iff (MAIS.SelectionLaw.measurable_keySet ε hLm).aemeasurable).2 inferInstance,
      MAIS.SelectionLaw.tendsto_law_apply μ hw hLm hL hε⟩
  · intro ε hε hpos hsmall
    exact canonical_quantitative G hτ hr hpos hsmall p v htraj (fun n => hw n)
      (fun s k => (hL s k).comp tendsto_natCast_atTop_atTop) hε

end
end MAIS.O5Regular
#print axioms MAIS.O5Regular.collapse_or_below_baseline
#print axioms MAIS.O5Regular.nonzero_endpoint_of_finite_length
#print axioms MAIS.O5Regular.gaussian_real_time_law_quantitative

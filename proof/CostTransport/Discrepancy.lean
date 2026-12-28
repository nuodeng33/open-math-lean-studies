module

public import CostTransport.Cuts

@[expose] public section
namespace MultiplicationBudget.CostTransport
open ReverseBounds StableProfiles CostFlatness Finset MeasureTheory Filter
noncomputable section

variable {μ : Measure ℝ} {π : Measure (ℝ × ℝ)} {δ : ℝ} {J : Set ℝ}

lemma cuts (h : J.OrdConnected) :
    ∃ L U : Set ℝ, IsLowerSet L ∧ IsLowerSet U ∧ L ⊆ U ∧ J = U \ L := by
  let U : Set ℝ := lowerClosure J
  have hu : IsLowerSet U := (lowerClosure J).lower
  have subset : J ⊆ U := fun _ hx => mem_lowerClosure.mpr ⟨_,hx,le_rfl⟩
  have hl : IsLowerSet (U \ J) := by
    intro x y le hy
    obtain ⟨z,hz,lt⟩ := mem_lowerClosure.mp hy.1
    exact ⟨hu le hy.1,fun hx => hy.2 (h.out hx hz ⟨le,lt⟩)⟩
  exact ⟨U \ J,U,hl,hu,Set.sdiff_subset,by tauto_set⟩

theorem interval_bound (h : Coupling μ uniform π) (hJ : J.OrdConnected) (pos : 0 < δ) :
    |μ.real J-uniform.real J| ≤ 2*(δ+(∫ p, gap p ∂π)/δ) := by
  have pm : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    rw [←h.source,Measure.map_apply measurable_fst MeasurableSet.univ,Set.preimage_univ]
    exact h.probability.measure_univ
  have pu := uniform_probability
  obtain ⟨L,U,hl,hu,sub,rfl⟩ := cuts hJ
  rw [measureReal_sdiff sub hl.ordConnected.measurableSet,
    measureReal_sdiff sub hl.ordConnected.measurableSet,abs_le]
  constructor <;> linarith only [abs_le.mp (cut_bound h hl pos),abs_le.mp (cut_bound h hu pos)]

open scoped Classical in
lemma empirical_mass (P : Sample) (K : ℝ) (hJ : MeasurableSet J) :
    (empirical P K).real J = ((P.s.filter fun i => P.c i/K ∈ J).card:ℝ)/P.N := by
  rw [measureReal_def,empirical,smul_apply,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (div_nonneg zero_le_one (n_nonneg _)),sum_apply,
    ENNReal.toReal_sum (fun i _ => measure_ne_top _ _)]
  have eq (i : ℕ) : ((Measure.dirac (P.c i/K)) J).toReal =
      if P.c i/K ∈ J then (1:ℝ) else 0 := by
    rw [Measure.dirac_apply' _ hJ]
    by_cases hx : P.c i/K ∈ J <;> simp [hx]
  simp_rw [eq,sum_boole]
  ring

end
end MultiplicationBudget.CostTransport

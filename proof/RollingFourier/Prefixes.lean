module
public import RollingFourier.RetainedChecks

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open MeasureTheory ProbabilityTheory Finset
noncomputable section
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

omit [Fintype A] [MeasurableSingletonClass A] in
/-- Any fixed injective sublist of an actual supplied independent
proposal list has the smaller iid product law, not an additional
independence assumption. In particular this includes every prefix. -/
theorem iid_sublist_map (p : PMF A) (N T : ℕ) (e : Fin T → Fin N)
    (he : Function.Injective e) :
    (Measure.pi (fun _ : Fin N => p.toMeasure)).map
      (fun ω (i : Fin T) => ω (e i)) = Measure.pi (fun _ : Fin T => p.toMeasure) := by
  let μ := Measure.pi (fun _ : Fin N => p.toMeasure)
  have hInd : iIndepFun (fun (i : Fin N) (ω : Fin N → A) => ω i) μ :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have H := (hInd.precomp he).map_fun_eq_pi_map
    (fun i => (measurable_pi_apply (e i)).aemeasurable)
  change μ.map (fun ω (i : Fin T) => ω (e i)) = _
  rw [H]
  congr
  funext i
  exact (measurePreserving_eval (fun _ : Fin N => p.toMeasure) (e i)).map_eq

/-- Finite union of actual fixed prefixes. No conditioning on the chosen
retained sublist or future stopping time is used; all candidate prefix
checks are imposed on the initially supplied list. -/
theorem iid_prefix_union (p : PMF A) (N : ℕ) (S : Finset ℕ)
    (hS : ∀ T ∈ S, T ≤ N)
    (E : (T : ℕ) → Set (Fin T → A)) (ρ : ℕ → ℝ)
    (hcap : ∀ T ∈ S, (Measure.pi (fun _ : Fin T => p.toMeasure)).real (E T) ≤ ρ T) :
    (Measure.pi (fun _ : Fin N => p.toMeasure)).real
      (⋃ T ∈ S, {ω | ∃ h : T ≤ N, (fun i : Fin T => ω (Fin.castLE h i)) ∈ E T}) ≤
      ∑ T ∈ S, ρ T := by
  classical
  apply (measureReal_biUnion_finset_le S _).trans
  apply sum_le_sum
  intro T hT
  let e : Fin T → Fin N := Fin.castLE (hS T hT)
  have he : Function.Injective e := Fin.castLE_injective _
  have hmap := iid_sublist_map p N T e he
  have hset : {ω : Fin N → A | ∃ h : T ≤ N, (fun i : Fin T => ω (Fin.castLE h i)) ∈ E T} =
      (fun ω i => ω (e i)) ⁻¹' E T := by
    ext ω
    constructor
    · rintro ⟨h,hh⟩
      exact hh
    · intro h
      exact ⟨hS T hT,h⟩
  rw [hset,measureReal_def,← Measure.map_apply (Measurable.of_eval fun i => measurable_pi_apply (e i)) (Set.toFinite _).measurableSet,hmap]
  exact hcap T hT

end
end MultiplicationBudget.RollingFourier

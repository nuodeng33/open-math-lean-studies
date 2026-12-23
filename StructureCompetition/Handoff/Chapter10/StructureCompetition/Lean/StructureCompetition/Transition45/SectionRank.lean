module

public import StructureCompetition.Transition45.SevenLocal

/-! An analytic section over every target proves regularity of the solved root in equal dimensions. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

variable {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
variable {p : P} {x : X} {y : Y} {f : P × X → Y} {r : P × Y → X}

omit [CompleteSpace P] [CompleteSpace X] [CompleteSpace Y] in
theorem section_derivative (hf : AnalyticAt ℝ f (p,x)) (hr : AnalyticAt ℝ r (p,y))
    (eq : r (p,y) = x) (right : ∀ᶠ z in 𝓝 (p,y), f (z.1,r z) = z.2) (v : Y) :
    fderiv ℝ f (p,x) (0,fderiv ℝ r (p,y) (0,v)) = v := by
  have hd : HasFDerivAt f (fderiv ℝ f (p,x)) (p,r (p,y)) := by
    rw [eq];exact hf.hasStrictFDerivAt.hasFDerivAt
  have base : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ P Y) (p,y) := hasFDerivAt_fst
  have he := hd.comp (f := fun z => (z.1,r z)) (p,y)
    (base.prodMk hr.hasStrictFDerivAt.hasFDerivAt)
  have same := he.unique (hasFDerivAt_snd.congr_of_eventuallyEq right)
  exact congrArg (fun L : P × Y →L[ℝ] Y => L (0,v)) same

omit [CompleteSpace P] in
theorem section_regular [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (hd : Module.finrank ℝ X = Module.finrank ℝ Y)
    (hf : AnalyticAt ℝ f (p,x)) (hr : AnalyticAt ℝ r (p,y))
    (eq : r (p,y) = x) (right : ∀ᶠ z in 𝓝 (p,y), f (z.1,r z) = z.2) :
    Regular f (p,x) := by
  let L := fderiv ℝ f (p,x) ∘L ContinuousLinearMap.inr ℝ P X
  have surj : Function.Surjective L.toLinearMap :=
    fun v => ⟨_,section_derivative hf hr eq right v⟩
  have inj : Function.Injective L.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr surj
  exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr surj),rfl⟩

end
end StructureCompetition.Transition45

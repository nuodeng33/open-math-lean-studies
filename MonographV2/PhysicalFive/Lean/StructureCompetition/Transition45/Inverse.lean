module

public import StructureCompetition.Transition45.Stable
public import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-! Real analytic inverse functions in Banach spaces, in a form suitable for product charts. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

variable {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

omit [CompleteSpace X] [CompleteSpace Y] in
theorem inverse_analytic (g : OpenPartialHomeomorph X Y) {x : X} (hx : x ∈ g.source)
    (ha : AnalyticAt ℝ g x) (hi : (fderiv ℝ g x).IsInvertible) :
    AnalyticAt ℝ g.symm (g x) := by
  obtain ⟨p,hp⟩ := ha
  obtain ⟨i,he⟩ := hi
  refine (g.hasFPowerSeriesAt_symm hx hp (i := i) ?_).analyticAt
  apply (continuousMultilinearCurryFin1 ℝ X Y).injective
  exact (hp.hasFDerivAt.fderiv.symm.trans he.symm).trans
    ((continuousMultilinearCurryFin1 ℝ X Y).apply_symm_apply i.toContinuousLinearMap).symm

theorem implicit_analytic (φ : ImplicitFunctionData ℝ X Y P)
    (hl : AnalyticAt ℝ φ.leftFun φ.pt) (hr : AnalyticAt ℝ φ.rightFun φ.pt) :
    AnalyticAt ℝ φ.toOpenPartialHomeomorph.symm (φ.leftFun φ.pt,φ.rightFun φ.pt) :=
  by
    rw [← φ.prodFun_apply,← φ.toOpenPartialHomeomorph_coe]
    apply inverse_analytic _ φ.pt_mem_toOpenPartialHomeomorph_source
    · rw [φ.toOpenPartialHomeomorph_coe]
      rw [show φ.prodFun = fun z => (φ.leftFun z,φ.rightFun z) from funext φ.prodFun_apply]
      exact hl.prod hr
    rw [φ.toOpenPartialHomeomorph_coe]
    exact φ.isInvertible_fderiv_prodFun

end
end StructureCompetition.Transition45

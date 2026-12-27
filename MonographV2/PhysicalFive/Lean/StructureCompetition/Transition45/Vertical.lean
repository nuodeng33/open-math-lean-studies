module

public import StructureCompetition.Transition45.AnalyticDivision
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

/-! The distinguished one-dimensional derivative is analytic in all variables. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {p : P} {t : ℝ} {z : P × ℝ} {f g : P × ℝ → ℝ}

def vertical (f : P × ℝ → ℝ) (z : P × ℝ) := fderiv ℝ f z (0,1)

theorem vertical_analytic (h : AnalyticAt ℝ f z) : AnalyticAt ℝ (vertical f) z :=
  ((ContinuousLinearMap.apply ℝ ℝ ((0,1) : P × ℝ)).analyticAt _).comp h.fderiv

theorem vertical_deriv (h : AnalyticAt ℝ f (p,t)) :
    HasDerivAt (fun a => f (p,a)) (vertical f (p,t)) t := by
  have hd : HasFDerivAt (fun x : ℝ => (p,x)) (.inr ℝ P ℝ) t :=
    (hasFDerivAt_const p t).prodMk (hasFDerivAt_id _)
  exact (h.hasStrictFDerivAt.hasFDerivAt.comp t hd).hasDerivAt

theorem regular_iff : Regular f z ↔ vertical f z ≠ 0 := by
  let L := fderiv ℝ f z ∘L ContinuousLinearMap.inr ℝ P ℝ
  change L.IsInvertible ↔ L 1 ≠ 0
  refine ⟨fun h he => one_ne_zero (h.injective (he.trans (map_zero L).symm)),?_⟩
  intro ne
  refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (.mk0 (L 1) ne), ContinuousLinearMap.ext_ring ?_⟩
  simp

theorem vertical_agrees (h : AnalyticAt ℝ f (p,t)) :
    vertical f (p,t) = deriv (fun a => f (p,a)) t := (vertical_deriv h).deriv.symm

theorem vertical_eq (eq : f =ᶠ[𝓝 z] g) :
    vertical f z = vertical g z := by
  rw [vertical,vertical,eq.fderiv_eq]

end
end StructureCompetition.Transition45

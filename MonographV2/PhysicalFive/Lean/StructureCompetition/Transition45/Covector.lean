module

public import StructureCompetition.Transition45.Reduction

/-! The derivative of the signed critical value is the given cokernel on the parameter rows. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

variable {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {p : P} {a : X} {t : ℝ} {F : P × (X × ℝ) → Y × ℝ}
    {v : P × ℝ → X} {s : Bool → P → ℝ} {w : P → ℝ}
variable {H : P × (X × ℝ) → ℝ}
variable {k : X} {L : Y →L[ℝ] ℝ}
variable {c : P → ℝ} {d : ℝ} {u b : P × ℝ → ℝ}

theorem fixed_derivative {h : P → X} {g : P × X → ℝ}
    (hg : AnalyticAt ℝ g (p,a)) (hv : AnalyticAt ℝ h p) (he : h p = a)
    (hz : ∀ y : X, fderiv ℝ g (p,a) (0,y) = 0) (q : P) :
    fderiv ℝ (fun r => g (r,h r)) p q = fderiv ℝ g (p,a) (q,0) := by
  have hg' : HasFDerivAt g (fderiv ℝ g (p,a)) (p,h p) := by
    rw [he];exact hg.hasStrictFDerivAt.hasFDerivAt
  have hd := hg'.comp (f := fun r => (r,h r)) p
    ((hasFDerivAt_id _).prodMk hv.hasStrictFDerivAt.hasFDerivAt)
  change fderiv ℝ (g ∘ fun r => (r,h r)) p q = _
  rw [hd.fderiv]
  change fderiv ℝ g (p,a) (q,fderiv ℝ h p q) = _
  rw [show (q,fderiv ℝ h p q) = (q,0)+(0,fderiv ℝ h p q) by simp,map_add,hz,add_zero]

theorem FoldTest.level_derivative (h : FoldTest F p a t k L)
    (hv : AnalyticAt ℝ v (p,t)) (hb : Branch (tangent F) 0 (p,t) a v)
    (hc : AnalyticAt ℝ c p) (he : c p=t) (q : P) :
    fderiv ℝ (level (scalar F v) c) p q = fderiv ℝ (measured F L) (p,a,t) (q,0) := by
  let g := fun r => (r,c r)
  have ha : AnalyticAt ℝ g p := analyticAt_id.prod hc
  have eq : g p = (p,t) := Prod.ext rfl he
  let z := fun r => (v (g r),c r)
  have hz : AnalyticAt ℝ z p := (hv.comp_of_eq ha eq).prod hc
  have center : z p = (a,t) := Prod.ext ((congrArg v eq).trans hb.start) he
  have same : level (scalar F v) c =ᶠ[𝓝 p] fun r => measured F L (r,z r) := by
    have ht : Tendsto g (𝓝 p) (𝓝 (p,t)) := by rw [← eq];exact ha.continuousAt
    exact ht.eventually (reduction_eq (L := L) hb)
  rw [same.fderiv_eq]
  exact fixed_derivative h.measure hz center h.left q

end
end StructureCompetition.Transition45

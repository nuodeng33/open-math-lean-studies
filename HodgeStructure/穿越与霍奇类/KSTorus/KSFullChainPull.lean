import KSFullFaithful

namespace KSTorus
open KSClifford Finset
open scoped Matrix
noncomputable section
variable {N : Type*} [Fintype N] [DecidableEq N]

def tangentLift (Z : Mat ℤ N) : (N → ℝ) →L[ℝ] (N → ℝ) where
  toFun x := (R (Q Z))ᵀ *ᵥ x
  map_add' x y := Matrix.mulVec_add _ _ _
  map_smul' t x := Matrix.mulVec_smul _ _ _
  cont := by
    apply continuous_pi
    intro i
    simp only [Matrix.mulVec,dotProduct]
    fun_prop

theorem latticeLift (Z : Mat ℤ N) (u : N → ℤ) :
    tangentLift Z (lattice u) = lattice (Zᵀ *ᵥ u) := by
  funext i
  simp [tangentLift,Matrix.mulVec,dotProduct,lattice,rentry,qentry]

variable {n : ℕ}

def transferForm (Z : Mat ℤ N) (w : (N → ℝ) → Flat N n) (x : N → ℝ) : Flat N n :=
  (w (tangentLift Z x)).compContinuousLinearMap (tangentLift Z)

theorem pullDiff (Z : Mat ℤ N) {w : (N → ℝ) → Flat N n}
    (hw : ContDiff ℝ 1 w) : ContDiff ℝ 1 (transferForm Z w) := by
  exact (ContinuousAlternatingMap.compContinuousLinearMapCLM (ι:=Fin n) (F:=ℝ)
     (tangentLift Z)).contDiff.comp (hw.comp (tangentLift Z).contDiff)

theorem pullPeriodic (Z : Mat ℤ N) {w : (N → ℝ) → Flat N n}
    (hw : periodic w) : periodic (transferForm Z w) := by
  intro x a
  rw [transferForm,map_add,latticeLift,hw,transferForm]

theorem natural (Z : Mat ℤ N) {w : (N → ℝ) → Flat N n}
    (hw : ContDiff ℝ 1 w) : extDeriv (transferForm Z w) = transferForm Z (extDeriv w) := by
  funext x
  have e := extDeriv_pullback (x:=x) (ω:=w) (f:=tangentLift Z)
    (hw.differentiable (by decide) _) ((tangentLift Z).contDiff.contDiffAt)
    (le_refl (minSmoothness ℝ 2))
  simp only [ContinuousLinearMap.fderiv] at e
  exact e

theorem chainValue (Z : Mat ℤ N) {w : (N → ℝ) → Flat N n}
    (hw : ContDiff ℝ 1 w) (x : N → ℝ) (v : Fin (n+1) → N → ℝ) :
    extDeriv (transferForm Z w) x v =
      extDeriv w (tangentLift Z x) (fun i => tangentLift Z (v i)) := by
  rw [natural Z hw]
  rfl

end
end KSTorus

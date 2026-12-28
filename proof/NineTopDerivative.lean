module
public import NineRawDerivative

/-! The two exceptional rows of the raw derivative supply arbitrary complementary
directions. Their effects on the lower coefficients need not vanish. -/
@[expose] public section
namespace MultiplicationBudget.Nine
open Polynomial OrderedB Filter Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000

theorem ordered_top {g : Full} (h₀ : g 0 = 0) (h₁ : g 32 = 1) (v : Full) :
    fderiv ℝ ordered g v 32 = v 32 ∧ fderiv ℝ ordered g v 31 = 8 * v 0 := by
  have hd := hasFDerivAt_pi'.mp (ordered_differentiable g).hasFDerivAt
  have hu := hd 32
  have hv := hd 31
  rw [show (fun x => ordered x 32) = (fun x : Full => x 32) from funext fun x => (raw_top x).1] at hu
  rw [show (fun x => ordered x 31) = (fun x : Full => x 32 * (8*x 0)) from funext fun x => (raw_top x).2] at hv
  have a := hasFDerivAt_apply (𝕜 := ℝ) 32 g
  have b := (hasFDerivAt_apply (𝕜 := ℝ) 0 g).const_mul 8
  refine ⟨DFunLike.congr_fun (hu.unique a) v,?_⟩
  have e := DFunLike.congr_fun (hv.unique (a.mul b)) v
  change fderiv ℝ ordered g v 31 = g 32 * (8*v 0) + (8*g 0)*v 32 at e
  simpa [h₀,h₁] using e

theorem complete_rows {g : Full} (h₀ : g 0 = 0) (h₁ : g 32 = 1)
    (hl : ∀ y : Full, y 31 = 0 → y 32 = 0 → ∃ t : Full, fderiv ℝ ordered g t = y) :
    (fderiv ℝ ordered g).IsInvertible := by
  let A := fderiv ℝ ordered g
  have hs : Function.Surjective A.toLinearMap := by
    intro y
    let v : Full := fun i => if i = 0 then y 31 / 8 else if i = 32 then y 32 else 0
    have ht : A v 32 = y 32 := (ordered_top h₀ h₁ v).1
    have hn : A v 31 = y 31 := by
      rw [show A v 31 = 8 * v 0 from (ordered_top h₀ h₁ v).2]
      change 8 * (y 31 / 8) = y 31
      ring
    obtain ⟨u,hu⟩ := hl (y - A v) (sub_eq_zero.mpr hn.symm) (sub_eq_zero.mpr ht.symm)
    refine ⟨u+v,?_⟩
    change A (u+v) = y
    rw [map_add,show A u = _ from hu,sub_add_cancel]
  have hb := And.intro (LinearMap.injective_iff_surjective.mpr hs) hs
  exact ⟨(LinearEquiv.ofBijective A.toLinearMap hb).toContinuousLinearEquiv,rfl⟩

#print axioms ordered_top
#print axioms complete_rows
end
end MultiplicationBudget.Nine

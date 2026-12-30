import KSFullHeightCarrier

namespace KSHeight
open KSSeed KSOuter
open scoped Matrix Manifold ContDiff
noncomputable section

abbrev Map (I J : Type*) [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] :=
  Atlas.Column I →L[ℂ] Atlas.Column J

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def op (A : Rect I J) : Map I J := A.mulVecLin.toContinuousLinearMap

theorem eval (A : Rect I J) (v : Atlas.Column I) :
    op A v = A *ᵥ v := rfl

theorem before (A : Rect I J) (V : Tensor I) :
    op (A*V) = (op A).comp (Atlas.operator V) := by
  apply ContinuousLinearMap.ext
  intro v
  rw [ContinuousLinearMap.comp_apply,eval,eval,Atlas.eval,Matrix.mulVec_mulVec]

theorem after (T : Tensor J) (A : Rect I J) :
    op (T*A) = (Atlas.operator T).comp (op A) := by
  apply ContinuousLinearMap.ext
  intro v
  rw [ContinuousLinearMap.comp_apply,eval,eval,Atlas.eval,Matrix.mulVec_mulVec]

theorem represent (f : Map I J) : ∃ G, op G = f := by
  refine ⟨f.toLinearMap.toMatrix',?_⟩
  apply ContinuousLinearMap.ext
  intro v
  change (f.toLinearMap.toMatrix'.mulVecLin) v = _
  rw [LinearMap.mulVecLin_toMatrix']
  rfl

theorem entries {g : Pair → Rect I J} {z : Pair}
    (h : ContDiffAt ℂ ω (fun y => op (g y)) z) (u : Bits J) (v : Bits I) :
    DifferentiableAt ℂ (fun y => g y u v) z := by
  have k := (h.clm_apply (contDiffAt_const (c:=Pi.single v (1:ℂ)))).differentiableAt (by simp)
  simpa only [eval,Matrix.mulVec_single_one,Matrix.col_apply] using differentiableAt_pi.mp k u

open KSOuter.Atlas

theorem invertible {B : Type*} [Fintype B] (F : I → Slot B)
    (L : Multiplier B) (a : KSOuter.Lattice B) (x : Ambient B) :
    Function.Injective (total F L a x).mulVec := by
  have m : total F L (-a) (x+embed a)*total F L a x = 1 := by
    rw [←Atlas.plus,neg_add_cancel,Atlas.zero]
  have v : Function.LeftInverse (total F L (-a) (x+embed a)).mulVec
      (total F L a x).mulVec := by
    intro y
    rw [Matrix.mulVec_mulVec,m,Matrix.one_mulVec]
  exact v.injective

end
end KSHeight
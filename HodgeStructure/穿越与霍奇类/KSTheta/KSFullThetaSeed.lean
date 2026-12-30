import KSFullThetaObstruction
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace KSSeed
open Complex
open scoped Matrix
noncomputable section

abbrev R2 := Matrix (Fin 2) (Fin 2) ℂ
def moveU (u : ℂ) : R2 := !![1,0;0,(phi u)⁻¹]
def moveV (u v : ℂ) : R2 := !![1,theta u;0,phi v]
def invert (u : ℂ) : R2 := !![1,theta u;0,-1]

theorem commute (u v : ℂ) :
    moveV (u+I) v * moveU u = moveU u * moveV u v := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [moveU,moveV,thetaShift,Matrix.mul_apply,Fin.sum_univ_two,
       mul_comm,phiUnit]

theorem reversesU (u : ℂ) :
    moveU (-u-I) * invert (u+I) * moveU u = invert u := by
  have w : (phi (-u-I))⁻¹ = phi u := inv_eq_of_mul_eq_one_right (inversePhi u)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [invert,moveU,w,thetaShift,Matrix.mul_apply,Fin.sum_univ_two,
      mul_comm,phiUnit]

theorem reversesV (u v : ℂ) :
    moveV (-u) (-v-I) * invert u * moveV u v = invert u := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [invert,moveV,thetaEven,Matrix.mul_apply,Fin.sum_univ_two,inversePhi]

theorem involutive (u : ℂ) : invert (-u) * invert u = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [invert,thetaEven,Matrix.mul_apply,Fin.sum_univ_two]

theorem types (u v : ℂ) :
    (moveU u).det = (phi u)⁻¹ ∧ (moveV u v).det = phi v ∧
    moveU u *ᵥ ![1,0] = ![1,0] ∧ moveV u v *ᵥ ![1,0] = ![1,0] := by
  refine ⟨by simp [moveU,Matrix.det_fin_two],by simp [moveV,Matrix.det_fin_two],?_,?_⟩
  all_goals funext i; fin_cases i <;> simp [moveU,moveV,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

theorem noRightInverse {s : ℂ → ℂ → Fin 2 → ℂ}
    (h : ∀ u, Differentiable ℂ (fun v => s u v 0))
    (right : ∀ u v, s u v 1 = 1)
    (p : ∀ u v, s u (v+1) = s u v)
    (k : ∀ u v, moveV u v *ᵥ s u v = phi v • s u (v+I)) : False := by
  apply noSplit h
  · intro u v
    rw [p]
  intro u v
  have q := congrFun (k u v).symm 0
  simpa [moveV,Matrix.mulVec,dotProduct,Fin.sum_univ_two,right] using q

end
end KSSeed

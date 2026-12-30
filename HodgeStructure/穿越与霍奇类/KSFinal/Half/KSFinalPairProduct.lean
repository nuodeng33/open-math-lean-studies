import KSFinalSmallFrames

namespace KSFinal
noncomputable section
open Forms KSFull
namespace Actual

local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)



def vecQ (d : ℚ) : (Fin 8 → ℚ) →ₗ[ℚ] QMat where
  toFun x := ∑ i, x i • eV d i
  map_add' x y := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply,smul_eq_mul,smul_smul,Finset.smul_sum,RingHom.id_apply]

theorem vecQ_axis (d : ℚ) (i : Fin 8) :
    vecQ d (axis ℚ i) = eV d i := by
  change (∑ j, axis ℚ i j • eV d j) = _
  simp [axis,Pi.single_apply,ite_smul]

theorem vecQ_blend (d : ℚ) (i j : Fin 8) (a b : ℚ) :
    vecQ d (blend i j a b) = a • eV d i + b • eV d j := by
  rw [blend,map_add,map_smul,map_smul,vecQ_axis,vecQ_axis]

theorem base_rat (z : QMat) : base ℚ z = z := by
  ext i j
  rw [change_apply]
  exact Rat.cast_id _

theorem rational_vector (d : ℚ) (x : Fin 8 → ℚ) :
    (fibre ℚ).vec (includeV ℚ d x) = vecQ d x := by
  rw [expandV]
  simp only [base_rat]
  rfl

theorem rational_period (d : ℚ) (x y : Fin 8 → ℚ) (z : QMat) :
    intertwines ℚ d x y z ↔
      vecQ d x * vecQ d y * z = z * (vecQ d x * vecQ d y) := by
  rw [intertwines,periodV,KSClifford.System.rotation,rational_vector,rational_vector,base_rat]

def fourPass (d : ℚ) (z : QMat) :=
  ∀ i : Fin 4, intertwines ℚ d (fourX d i) (fourY d i) z

theorem says_first (d : ℚ) (z : QMat) (h : fourPass d z) :
    eV d 1 * eV d 2 * z = z * (eV d 1 * eV d 2) := by
  have ht := (rational_period _ _ _ _).mp (h 0)
  simp only [fourX,fourY,Fin.cons_zero,vecQ_axis] at ht
  exact ht

theorem says_others (d : ℚ) (z : QMat) (h : fourPass d z) (i : Fin 3) :
    let a := hyperbola (weight3 d i)
    let c := partner a.1
    let X := a.1 • eV d 1 + a.2 • eV d (negFirst i)
    let Y := c.1 • eV d 2 + c.2 • eV d (negLast i)
    X*Y*z = z*(X*Y) := by
  have ht := (rational_period _ _ _ _).mp (h i.succ)
  simp only [fourX,fourY,Fin.cons_succ,testX,testY,vecQ_blend] at ht
  exact ht

end Actual

end
end KSFinal

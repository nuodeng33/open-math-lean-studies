import KSFullOrbit
import KSFullHodge
namespace KSClifford.System
open Finset
open scoped Matrix
variable {K I N : Type*} [Field K] [Fintype N] [DecidableEq N] [Fintype I]
variable (F : System K I N)

theorem vecSub (x y : I → K) : F.vec (x-y) = F.vec x - F.vec y := by
  simp only [vec,Pi.sub_apply,sub_smul,sum_sub_distrib]

theorem vecScale (s : K) (x : I → K) : F.vec (s • x) = s • F.vec x := by
  simp only [vec,Pi.smul_apply,smul_eq_mul,smul_sum,smul_smul]

variable [DecidableEq I] [CharZero K]

theorem vectorUnit (w : I → K) (h : F.dot w w ≠ 0) : IsUnit (F.vec w) := by
  have h₁ : F.vec w * (F.dot w w)⁻¹ • F.vec w = 1 := by
    rw [mul_smul_comm,F.vecSquare,inv_smul_smul₀ h]
  have h₂ : ((F.dot w w)⁻¹ • F.vec w) * F.vec w = 1 := by
    rw [smul_mul_assoc,F.vecSquare,inv_smul_smul₀ h]
  exact ⟨⟨F.vec w, (F.dot w w)⁻¹ • F.vec w, h₁, h₂⟩,rfl⟩

theorem intertwineOne (w x : I → K) (h : F.dot w w ≠ 0) :
    F.vec w * F.vec x = -(F.vec (F.flipV w x) * F.vec w) := by
  rw [flipV,vecSub,vecScale,sub_mul,smul_mul_assoc,F.vecSquare,smul_smul,
    div_mul_cancel₀ _ h,neg_sub,←F.clifford,add_sub_cancel_right]

theorem intertwineRotation (w x y : I → K) (h : F.dot w w ≠ 0) :
    F.vec w * F.rotation x y = F.rotation (F.flipV w x) (F.flipV w y) * F.vec w := by
  rw [rotation,rotation,←Matrix.mul_assoc,F.intertwineOne _ _ h,neg_mul,
    Matrix.mul_assoc,F.intertwineOne w y h,mul_neg,neg_neg,Matrix.mul_assoc]

theorem scaleChi (w : I → K) :
   F.vec w * F.χ * (F.vec w)ᵀ = F.dot w w • F.χ := by
  rw [Matrix.mul_assoc,←F.liftCompat,←Matrix.mul_assoc,F.vecSquare,smul_mul_assoc,one_mul]

theorem scaleP (w : I → K) (i : I) :
    F.vec w * F.P i * (F.vec w)ᵀ =
       (2*F.ν i*w i) • F.plane w - F.dot w w • F.P i := by
  have e : F.vec w * F.E i * F.vec w =
       (2*F.ν i*w i) • F.vec w - F.dot w w • F.E i := by
    have k := F.letter_anti i w
    rw [add_comm] at k
    rw [eq_sub_of_add_eq k, sub_mul,smul_mul_assoc,one_mul,
       Matrix.mul_assoc,F.vecSquare,mul_smul_comm,mul_one]
  rw [P,Matrix.mul_assoc,Matrix.mul_assoc,←F.liftCompat,←Matrix.mul_assoc (F.E i),
     ←Matrix.mul_assoc,←Matrix.mul_assoc,e,sub_mul,smul_mul_assoc,smul_mul_assoc,plane]

def operator (w : Fin 4 → I → K) :=
   (F.vec (w 3) * F.vec (w 2)) * (F.vec (w 1) * F.vec (w 0))

def multiplier (w : Fin 4 → I → K) :=
   (F.dot (w 3) (w 3) * F.dot (w 2) (w 2)) *
     (F.dot (w 1) (w 1) * F.dot (w 0) (w 0))

theorem unitOp (w : Fin 4 → I → K) (h : F.regular w) : IsUnit (F.operator w) :=
   ((F.vectorUnit _ (h 3)).mul (F.vectorUnit _ (h 2))).mul
     ((F.vectorUnit _ (h 1)).mul (F.vectorUnit _ (h 0)))

omit [DecidableEq I] [CharZero K] in
theorem mulNZ (w : Fin 4 → I → K) (h : F.regular w) : F.multiplier w ≠ 0 :=
   mul_ne_zero (mul_ne_zero (h 3) (h 2)) (mul_ne_zero (h 1) (h 0))

theorem intertwine (w : Fin 4 → I → K) (h : F.regular w) (x y : I → K) :
    F.operator w * F.rotation x y =
       F.rotation (F.move w x) (F.move w y) * F.operator w := by
   rw [operator,move,move,twiceV,twiceV,twiceV,twiceV]
   simp only [Matrix.mul_assoc]
   rw [F.intertwineRotation _ _ _ (h 0),←Matrix.mul_assoc (F.vec (w 1)),
       F.intertwineRotation _ _ _ (h 1),Matrix.mul_assoc,
       ←Matrix.mul_assoc (F.vec (w 2)),F.intertwineRotation _ _ _ (h 2),Matrix.mul_assoc,
       ←Matrix.mul_assoc (F.vec (w 3)),F.intertwineRotation _ _ _ (h 3),Matrix.mul_assoc]

end KSClifford.System

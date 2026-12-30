import KSFinalPolarPacket

namespace KSFinal
noncomputable section
namespace Quartic


open KSFull KSFinal.Actual KSFinal.Forms KSClifford
variable {d : ℚ} {x y : Fin 8 → ℝ}

local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)


open KSClifford.System

def asArray (A : QMat) : ArrayT ℚ 2 := fun i => A (i 0) (i 1)

theorem tensor_two (J : M ℝ) (A : QMat) (i : Fin 2 → KSFull.C) :
    action J (liftArray (asArray A)) i = D₂ J (base ℝ A) (i 0) (i 1) := by
  rw [action,Fin.sum_univ_two,D₂,Matrix.add_apply]
  simp only [inSlot,Pi.add_apply,liftArray,asArray,Function.update_self,
    Function.update_of_ne (by decide : (0:Fin 2) ≠ 1),
    Function.update_of_ne (by decide : (1:Fin 2) ≠ 0),
    Matrix.mul_apply,Matrix.transpose_apply,change_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm]
  rfl

theorem tensor_two_iff (J : M ℝ) (A : QMat) :
    action J (liftArray (asArray A)) = 0 ↔ D₂ J (base ℝ A) = 0 := by
  constructor
  · intro h
    ext i j
    have hh := tensor_two J A ![i,j]
    rw [h] at hh
    exact hh.symm
  · intro h
    funext i
    rw [tensor_two,h]
    rfl

theorem pair_intertwines (he : vDot ℝ d x y=0) (B : QMat) :
    action (periodV ℝ d x y) (liftArray (asArray (B*actual.χ))) = 0 ↔
      intertwines ℝ d x y B := by
  have hu : (fibre ℝ).χ=base ℝ actual.χ := rfl
  have hy := (chi_type he).2
  rw [← hu] at hy
  rw [tensor_two_iff,map_mul,← hu,(fibre ℝ).dPlane hy,intertwines]
  constructor
  · intro h
    have hc := congrArg (· * (fibre ℝ).dual) h
    rw [mul_assoc,(fibre ℝ).inverse,mul_one,zero_mul] at hc
    exact sub_eq_zero.mp hc
  · intro h
    rw [h,sub_self,zero_mul]

def detectsAll (d : ℚ) (x y : Fin 8 → ℝ) : Prop :=
  ∀ n, ∀ T : ArrayT ℚ n, action (periodV ℝ d x y) (liftArray T)=0 ↔
    ∀ u v, vDot ℝ d u u=1 → vDot ℝ d v v=1 → vDot ℝ d u v=0 →
      action (periodV ℝ d u v) (liftArray T)=0

theorem complete_of_all (hx : vDot ℝ d x x = 1) (hy : vDot ℝ d y y = 1)
    (he : vDot ℝ d x y = 0) (h : detectsAll d x y) : complete d x y := by
  intro z
  constructor
  · intro hz u v hu hv huv
    apply (pair_intertwines huv z).mp
    exact (h _ _).mp ((pair_intertwines he z).mpr hz) _ _ hu hv huv
  · intro h'
    exact h' _ _ hx hy he

end Quartic
end
end KSFinal

import KSFinalGShape

namespace KSFinal
noncomputable section
namespace Standard
open Filter Topology
variable {m r : ℕ}


variable {J : Type*} [Fintype J] [DecidableEq J]

def br (X Y : Matrix J J ℚ) := X*Y - Y*X

def closed (R : Submodule ℚ (Matrix J J ℚ)) := ∀ x∈R, ∀ y∈R, br x y∈R

theorem unit_prod {i j k l : J} {u v : ℚ} (h : j ≠ k) :
    Matrix.single i j u * Matrix.single k l v = 0 :=
  Matrix.single_mul_single_of_ne _ _ _ _ h _

omit [DecidableEq J] in
theorem br_swap (X Y : Matrix J J ℚ) : br X Y = -br Y X := (neg_sub _ _).symm

theorem br_scale (X Y : Matrix J J ℚ) (z : ℚ) : br (z • X) Y = z • br X Y := by
  rw [br,br,smul_mul_assoc,mul_smul_comm,smul_sub]

theorem br_scale' (X Y : Matrix J J ℚ) (z : ℚ) : br X (z • Y) = z • br X Y := by
  rw [br,br,smul_mul_assoc,mul_smul_comm,smul_sub]

omit [DecidableEq J] in
theorem br_neg_left (X Y : Matrix J J ℚ) : br (-X) Y = -br X Y := by
  rw [br,br,neg_mul,mul_neg,neg_sub_neg,neg_sub]

omit [DecidableEq J] in
theorem br_neg_right (X Y : Matrix J J ℚ) : br X (-Y) = -br X Y := by
  rw [br,br,neg_mul,mul_neg,neg_sub_neg,neg_sub]

theorem br_add (X Y Z : Matrix J J ℚ) : br (X+Y) Z = br X Z + br Y Z := by
  rw [br,br,br,add_mul,mul_add]
  abel

theorem br_add' (X Y Z : Matrix J J ℚ) : br X (Y+Z) = br X Y + br X Z := by
  rw [br,br,br,add_mul,mul_add]
  abel

namespace Shape
variable (s : Shape m r)

theorem same_start (i j k : Axis m r) (hij : i≠j) (hik : i≠k) :
    br (s.rot i j) (s.rot i k) = -(s.w i • s.rot j k) := by
  by_cases h : j=k
  · subst j
    rw [br,sub_self,s.rot_self,smul_zero,neg_zero]
  simp only [rot,br,sub_mul,mul_sub,unit_prod hij,unit_prod hik,unit_prod h,unit_prod (Ne.symm h),
    unit_prod hij.symm,unit_prod hik.symm,Matrix.single_mul_single_same,sub_zero,zero_sub,
    smul_sub,Matrix.smul_single,smul_eq_mul]
  abel

theorem unequal (i j k l : Axis m r) (hik : i≠k) (hil : i≠l) (hjk : j≠k) (hjl : j≠l) :
    br (s.rot i j) (s.rot k l) = 0 := by
  simp only [rot,br,sub_mul,mul_sub,unit_prod hik,unit_prod hil,unit_prod hjk,unit_prod hjl,
    unit_prod hik.symm,unit_prod hil.symm,unit_prod hjk.symm,unit_prod hjl.symm,sub_zero]

end Shape

end Standard
end
end KSFinal

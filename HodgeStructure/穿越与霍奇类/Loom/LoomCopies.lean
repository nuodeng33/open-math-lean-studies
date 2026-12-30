import LoomChange
import Mathlib.Algebra.BigOperators.Fin
namespace Sections
open Module Submodule
noncomputable section
variable {K : Type*} [Field K]
variable (e : Bool) (n : ℕ)

abbrev many (K : Type*) (n : ℕ) := Fin n → Row3 K

def copies3 (K : Type*) [Field K] (e : Bool) (n : ℕ) :
    many K n →ₗ[K] many K n →ₗ[K] Square3 K where
  toFun x :=
   { toFun := fun y => ∑ i, mode K e (x i) (y i)
     map_add' := by intros; simp [Finset.sum_add_distrib]
     map_smul' := by intros; simp [Finset.smul_sum] }
  map_add' := by intros; apply LinearMap.ext; intro; simp [Finset.sum_add_distrib]
  map_smul' := by intros; apply LinearMap.ext; intro; simp [Finset.smul_sum]

def unfold3 (K : Type*) [Field K] (n : ℕ) : many K (n+1) ≃ₗ[K] Row3 K × many K n where
  toFun x := (x 0,fun i => x i.succ)
  invFun y := Fin.cons y.1 y.2
  left_inv x := by funext i; cases i using Fin.cases <;> simp
  right_inv y := by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem copies3_size : finrank K (many K n) = 3*n := by
  rw [finrank_pi_fintype]; simp [mul_comm]

theorem step3 (x y : many K (n+1)) :
    copies3 K e (n+1) x y =
    stack (mode K e) (copies3 K e n) (unfold3 K n x) (unfold3 K n y) := by
  exact Fin.sum_univ_succ fun i => mode K e (x i) (y i)

end
end Sections

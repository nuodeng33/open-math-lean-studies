module

public import TensorFrontiers.TR19.FourMixed.Contraction

/-! A real orthogonal pair, completed by its vector product. Explicit
Parseval identities allow the same coordinates in both rows and columns. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Matrix

namespace TensorFrontiers.TR19.FourPfaffian

open Pencil Reduction FourMixed Extension

abbrev Axis := Fin 3 → ℝ

def normal (x y : Axis) : Axis :=
  ![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]

theorem normal_smul (a b : ℝ) (x y : Axis) :
    normal (a • x) (b • y) = (a * b) • normal x y := by
  funext i
  fin_cases i <;> simp [normal] <;> ring

theorem neg_normal (x y : Axis) : normal (-x) y = -normal x y := by
  simpa using normal_smul (-1) 1 x y

theorem normal_neg (x y : Axis) : normal x (-y) = -normal x y := by
  simpa using normal_smul 1 (-1) x y

theorem normal_cont {ι : Type} [TopologicalSpace ι] {x y : ι → Axis}
    (hx : Continuous x) (hy : Continuous y) :
    Continuous fun t => normal (x t) (y t) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [normal] <;> fun_prop

theorem first_dot (x y : Axis) : x ⬝ᵥ normal x y = 0 := by
  simp [dotProduct,Fin.sum_univ_three,normal]
  ring

theorem second_dot (x y : Axis) : y ⬝ᵥ normal x y = 0 := by
  simp [dotProduct,Fin.sum_univ_three,normal]
  ring

structure Axes (x y : Axis) : Prop where
  first : vecSq x = 1
  second : vecSq y = 1
  perp : x ⬝ᵥ y = 0

variable {x y : Axis}

theorem Axes.third (h : Axes x y) : vecSq (normal x y) = 1 := by
  have he : vecSq (normal x y) = vecSq x * vecSq y - (x ⬝ᵥ y)^2 := by
    simp [vecSq,Fin.sum_univ_three,normal,dotProduct]
    ring
  rw [he,h.first,h.second,h.perp]
  norm_num

theorem Axes.left (h : Axes x y) : Axes x (normal x y) :=
  ⟨h.first,h.third,first_dot ..⟩

theorem Axes.right (h : Axes x y) : Axes y (normal x y) :=
  ⟨h.second,h.third,second_dot ..⟩

theorem Axes.combo (h : Axes x y) (a b : ℝ) :
    vecSq (a • x + b • y) = a ^ 2 + b ^ 2 := by
  rw [← dot_self, add_dotProduct, dotProduct_add, dotProduct_add, dot_self,
    dot_self, vecSq_smul, vecSq_smul, h.first,h.second,
    dotProduct_comm (b • y) (a • x), smul_dotProduct,dotProduct_smul,h.perp]
  simp

set_option maxHeartbeats 2400000 in
theorem Axes.parseval (h : Axes x y) (z : Axis) :
    vecSq z = (x ⬝ᵥ z) ^ 2 + (y ⬝ᵥ z) ^ 2 + (normal x y ⬝ᵥ z) ^ 2 := by
  have e : (vecSq x * vecSq y - (x ⬝ᵥ y) ^ 2) * vecSq z =
      vecSq y * (x ⬝ᵥ z) ^ 2 + vecSq x * (y ⬝ᵥ z) ^ 2 +
      (normal x y ⬝ᵥ z) ^ 2 - 2 * (x ⬝ᵥ y) * (x ⬝ᵥ z) * (y ⬝ᵥ z) := by
    simp [vecSq,dotProduct,Fin.sum_univ_three,normal]
    ring
  simpa [h.perp,h.first,h.second] using e

theorem Axes.split {d : ℕ} (h : Axes x y) (n : Fin d → ℕ) (T : Tensor (prepend 3 n)) :
    frobSq (prepend 3 n) T =
      frobSq n (peel n T x) + frobSq n (peel n T y) + frobSq n (peel n T (normal x y)) := by
  rw [frobSq_fiber]
  simp only [frobSq, peel, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => h.parseval (fiber 3 n T j)

end TensorFrontiers.TR19.FourPfaffian

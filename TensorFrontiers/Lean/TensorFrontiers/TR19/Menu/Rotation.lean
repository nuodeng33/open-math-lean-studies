module

public import TensorFrontiers.TR19.Odd.Pencil
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!
# Small rotations in a plane through a prescribed unit vector

Use the rational parametrization of the unit circle. At parameter zero
the rotation is the identity. Opposite small parameters give two directions
whose average is a strict positive contraction of the prescribed vector.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TensorFrontiers.TR19.Menu.Rotation

open Pencil
open scoped Matrix

variable {k : ℕ}

/-- Complete the prescribed vector to an orthonormal pair. -/
theorem perpendicular (hk : 2 ≤ k) (x : Fin k → ℝ) (hx : vecSq x = 1) :
    ∃ y, vecSq y = 1 ∧ x ⬝ᵥ y = 0 := by
  have hne : x ≠ 0 := by
    rintro rfl
    simp [vecSq] at hx
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  have hcard : 1 < Fintype.card (Fin k) := by rw [Fintype.card_fin]; exact hk
  let _ : Nontrivial (Fin k) := Fintype.one_lt_card_iff_nontrivial.mp hcard
  obtain ⟨j,hji⟩ := exists_ne i
  let z := x i • (Pi.single j 1 : Fin k → ℝ) - x j • (Pi.single i 1 : Fin k → ℝ)
  have hz : x ⬝ᵥ z = 0 := by
    unfold z
    rw [dotProduct_sub, dotProduct_smul, dotProduct_smul,
      dotProduct_single_one, dotProduct_single_one, smul_eq_mul, smul_eq_mul]
    ring
  have hj : z j ≠ 0 := by simpa [z, Pi.single_apply, hji] using hi
  have hpos : 0 < vecSq z :=
    Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨j, Finset.mem_univ _, sq_pos_of_ne_zero hj⟩
  refine ⟨(Real.sqrt (vecSq z))⁻¹ • z, ?_, ?_⟩
  · rw [vecSq_smul, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  · rw [dotProduct_smul, hz, smul_zero]

def c (t : ℝ) := (1 - t ^ 2) / (1 + t ^ 2)

def s (t : ℝ) := 2 * t / (1 + t ^ 2)

theorem circle (t : ℝ) : c t ^ 2 + s t ^ 2 = 1 := by
  have hp : 0 < 1 + t ^ 2 := by positivity
  unfold c s
  field_simp
  ring

theorem c_strict {t : ℝ} (ht : 0 < t) (ht' : t < 1) : 0 < c t ∧ c t < 1 := by
  have hp : 0 < 1 + t ^ 2 := by positivity
  exact ⟨div_pos (by nlinarith) hp, (div_lt_iff₀ hp).mpr (by nlinarith)⟩

def turn (x y : Fin k → ℝ) (t : ℝ) (z : Fin k → ℝ) : Fin k → ℝ :=
  z + ((c t - 1) * (x ⬝ᵥ z) - s t * (y ⬝ᵥ z)) • x +
    (s t * (x ⬝ᵥ z) + (c t - 1) * (y ⬝ᵥ z)) • y

theorem turn_zero (x y z : Fin k → ℝ) : turn x y 0 z = z := by
  simp [turn, c, s]

theorem turn_prescribed {x y : Fin k → ℝ} (hx : vecSq x = 1) (ho : x ⬝ᵥ y = 0)
    (t : ℝ) : turn x y t x = c t • x + s t • y := by
  unfold turn
  rw [dotProduct_comm y x, dot_self, hx, ho]
  ext j
  simp
  ring

theorem turn_adjoint (x y : Fin k → ℝ) (t : ℝ) (v w : Fin k → ℝ) :
    v ⬝ᵥ turn x y (-t) w = turn x y t v ⬝ᵥ w := by
  have hc : c (-t) = c t := by simp [c]
  have hs : s (-t) = -s t := by simp [s, neg_div]
  simp only [turn, hc, hs, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
    smul_eq_mul]
  rw [dotProduct_comm v x, dotProduct_comm v y]
  ring

theorem turn_unit {x y : Fin k → ℝ} (hx : vecSq x = 1) (hy : vecSq y = 1)
    (ho : x ⬝ᵥ y = 0) (t : ℝ) (v : Fin k → ℝ) : vecSq (turn x y t v) = vecSq v := by
  let a := (c t - 1) * (x ⬝ᵥ v) - s t * (y ⬝ᵥ v)
  let b := s t * (x ⬝ᵥ v) + (c t - 1) * (y ⬝ᵥ v)
  change vecSq (v + a • x + b • y) = _
  rw [← dot_self]
  have ho' : y ⬝ᵥ x = 0 := (dotProduct_comm _ _).trans ho
  simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, dot_self, hx, hy, ho, ho']
  rw [dotProduct_comm v x, dotProduct_comm v y]
  unfold a b
  linear_combination ((x ⬝ᵥ v) ^ 2 + (y ⬝ᵥ v) ^ 2) * circle t

theorem continuous_turn (x y z : Fin k → ℝ) : Continuous (fun t => turn x y t z) := by
  unfold turn c s
  fun_prop (disch := intro t; positivity)

end TensorFrontiers.TR19.Menu.Rotation

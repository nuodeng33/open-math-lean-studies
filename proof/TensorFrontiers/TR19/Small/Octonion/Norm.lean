module

public import TensorFrontiers.TR19.Small.Octonion.Signs
import Mathlib.Tactic.Ring

/-! An orthogonal multiplication on the eight basis directions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset TensorFrontiers.TR19.Pencil
open scoped Matrix

namespace TensorFrontiers.TR19.Small.Octonion

variable {a b c : ℕ}

private theorem dot_sum (x : Fin a → ℝ) (f g : Fin a → Fin c → ℝ) :
    (∑ i, x i • f i) ⬝ᵥ (∑ i, x i • g i) =
      ∑ i, ∑ j, x i * x j * (f i ⬝ᵥ g j) := by
  rw [sum_dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dotProduct_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_assoc]

/-- Polarization can be summed on a truncated index set without extending
the inputs by zero. -/
theorem dot_of_polarized (x : Fin a → ℝ) (f g : Fin a → Fin c → ℝ) (D : ℝ)
    (h : ∀ i j, f i ⬝ᵥ g j + f j ⬝ᵥ g i = if i = j then 2 * D else 0) :
    (∑ i, x i • f i) ⬝ᵥ (∑ i, x i • g i) = vecSq x * D := by
  let S := (∑ i, x i • f i) ⬝ᵥ (∑ i, x i • g i)
  have he : S = ∑ i, ∑ j, x i * x j * (f i ⬝ᵥ g j) := dot_sum x f g
  have hr : S = ∑ i, ∑ j, x i * x j * (f j ⬝ᵥ g i) := by
    rw [he, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm (x j)]
  have hs : S + S = 2 * (vecSq x * D) := by
    calc
      S + S = (∑ i, ∑ j, x i * x j * (f i ⬝ᵥ g j)) +
          (∑ i, ∑ j, x i * x j * (f j ⬝ᵥ g i)) := congrArg₂ (· + ·) he hr
      _ = ∑ i, 2 * (x i ^ 2 * D) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        simp only [← mul_add,h]
        rw [Fintype.sum_eq_single i]
        · rw [ite_eq_left (show i = i from rfl)]
          ring
        intro j hj
        rw [ite_eq_right (Ne.symm hj), mul_zero]
      _ = _ := by rw [vecSq, Finset.sum_mul, Finset.mul_sum]
  change S = _
  exact mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0) (by rw [two_mul,hs])

def full (ha : a ≤ 8) (hb : b ≤ 8) : Table a b 8 :=
  fun i => Matrix.of fun j => row (Fin.castLE ha i) (Fin.castLE hb j)

theorem slice_row (ha : a ≤ 8) (hb : b ≤ 8) (x : Fin a → ℝ) (j : Fin b) :
    slice (full ha hb) x j =
      ∑ i, x i • row (Fin.castLE ha i) (Fin.castLE hb j) := by
  funext k
  simp only [slice,full,Matrix.sum_apply,Matrix.smul_apply,Matrix.of_apply,Finset.sum_apply,
    Pi.smul_apply]

theorem slice_gram (ha : a ≤ 8) (hb : b ≤ 8) (x : Fin a → ℝ) (j v : Fin b) :
    slice (full ha hb) x j ⬝ᵥ slice (full ha hb) x v =
      if j = v then vecSq x else 0 := by
  rw [slice_row, slice_row]
  have h (i u : Fin a) :
      row (Fin.castLE ha i) (Fin.castLE hb j) ⬝ᵥ row (Fin.castLE ha u) (Fin.castLE hb v) +
      row (Fin.castLE ha u) (Fin.castLE hb j) ⬝ᵥ row (Fin.castLE ha i) (Fin.castLE hb v) =
        if i = u then 2 * (if j = v then (1 : ℝ) else 0) else 0 := by
    simp only [polarized, (Fin.castLE_injective ha).eq_iff,
      (Fin.castLE_injective hb).eq_iff, mul_ite, mul_one, mul_zero]
  rw [dot_of_polarized x _ _ _ h]
  simp only [mul_ite,mul_one,mul_zero]

private theorem vecMul_eq (A : Matrix (Fin b) (Fin c) ℝ) (y : Fin b → ℝ) :
    y ᵥ* A = ∑ j, y j • A j := by
  funext k
  change (∑ j, y j * A j k) = _
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- The eight-square identity, with arbitrary input dimensions up to eight. -/
theorem full_norm (ha : a ≤ 8) (hb : b ≤ 8) (x : Fin a → ℝ) (y : Fin b → ℝ) :
    vecSq (y ᵥ* slice (full ha hb) x) = vecSq x * vecSq y := by
  let A := slice (full ha hb) x
  have h (j v : Fin b) : A j ⬝ᵥ A v + A v ⬝ᵥ A j = if j = v then 2 * vecSq x else 0 := by
    unfold A
    by_cases e : j = v
    · subst v
      simp [slice_gram, two_mul]
    simp [slice_gram, e, Ne.symm e]
  have he : vecSq (y ᵥ* A) = (y ᵥ* A) ⬝ᵥ (y ᵥ* A) := by simp only [vecSq,dotProduct,sq]
  rw [he, vecMul_eq, dot_of_polarized y A A _ h, mul_comm]

end TensorFrontiers.TR19.Small.Octonion

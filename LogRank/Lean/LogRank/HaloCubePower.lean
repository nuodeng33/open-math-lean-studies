module

public import LogRank.HaloCubeMean

/-! Exact coordinate recovery on every row of the Boolean cube forces a width cost. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Halo

open Finset Matrix

variable {r d : ℕ} {I J : Type} [Fintype I] [Fintype J]

theorem cube_scale (L : Fin r → Matrix J I ℝ) (a t : Fin r → ℝ) (ha : ∀ j, 0 ≤ a j)
    (hl : ∀ j v, (L j *ᵥ v) ⬝ᵥ (L j *ᵥ v) ≤ a j * (v ⬝ᵥ v)) (j : Fin r) :
    bounded (t j • L j) ((|t j| * Real.sqrt (a j))^2) := by
  intro v
  rw [mul_pow, sq_abs, Real.sq_sqrt (ha j), smul_mulVec, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, mul_assoc ((t j)^2)]
  exact mul_le_mul_of_nonneg_left (hl j v) (sq_nonneg _)

theorem cube_average (z : (Fin r → Bool) → I → ℝ)
    (u : (Fin r → Bool) → J → ℝ) (L : Fin r → Matrix J I ℝ) (t : Fin r → ℝ)
    (hu : ∀ x, u x ⬝ᵥ u x = 1)
    (he : ∀ x j, L j *ᵥ z x = (if x j then (-1:ℝ) else 1) • u x) :
    (Fintype.card (Fin r → Bool):ℝ)⁻¹ *
      (∑ x, u x ⬝ᵥ matrixSum (fun j => t j • L j) x *ᵥ z x) = ∑ j, t j := by
  have h (x : Fin r → Bool) :
      u x ⬝ᵥ matrixSum (fun j => t j • L j) x *ᵥ z x = ∑ j, t j := by
    rw [matrixSum, Matrix.sum_mulVec, dotProduct_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [smul_mulVec, smul_mulVec, he]
    change u x ⬝ᵥ (bitSign x j • t j • bitSign x j • u x) = _
    simp only [dotProduct_smul, smul_eq_mul, hu, mul_one]
    rw [mul_left_comm, ← sq, bitSign_sq, mul_one]
  simp_rw [h]
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (by positivity),
    one_mul]

theorem cube_weighted (z : (Fin r → Bool) → I → ℝ)
    (u : (Fin r → Bool) → J → ℝ) (L : Fin r → Matrix J I ℝ)
    (a t : Fin r → ℝ) (ha : ∀ j, 0 ≤ a j)
    (hz : ∀ x, z x ⬝ᵥ z x = 1) (hu : ∀ x, u x ⬝ᵥ u x = 1)
    (hl : ∀ j v, (L j *ᵥ v) ⬝ᵥ (L j *ᵥ v) ≤ a j * (v ⬝ᵥ v))
    (he : ∀ x j, L j *ᵥ z x = (if x j then (-1:ℝ) else 1) • u x) (d : ℕ) :
    (∑ j, t j)^(2*d) ≤
      (min (Fintype.card I) (Fintype.card J):ℝ) * pairCost d * (∑ j, t j ^ 2 * a j)^d := by
  have h := cube_mean z u (fun j => t j • L j) (fun j => |t j| * Real.sqrt (a j))
    hz hu (fun _ => mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (cube_scale L a t ha hl) d
  rw [cube_average z u L t hu he] at h
  simpa only [mul_pow, sq_abs, Real.sq_sqrt (ha _)] using h

theorem cube_strong {a : ℝ} (ha : 0 ≤ a)
    (z : (Fin r → Bool) → I → ℝ) (u : (Fin r → Bool) → J → ℝ)
    (L : Fin r → Matrix J I ℝ) (hz : ∀ x, z x ⬝ᵥ z x = 1) (hu : ∀ x, u x ⬝ᵥ u x = 1)
    (hl : ∀ j v, (L j *ᵥ v) ⬝ᵥ (L j *ᵥ v) ≤ a * (v ⬝ᵥ v))
    (he : ∀ x j, L j *ᵥ z x = (if x j then (-1:ℝ) else 1) • u x) (d : ℕ) :
    (r:ℝ)^(2*d) ≤
      (min (Fintype.card I) (Fintype.card J):ℝ) * ((d:ℝ)*r*a)^d := by
  have h := cube_weighted z u L (fun _ => a) (fun _ => 1) (fun _ => ha) hz hu hl he d
  simp only [one_pow, one_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at h
  apply h.trans
  rw [mul_assoc, mul_assoc (d:ℝ), mul_pow (d:ℝ)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pairCost_le d) (by positivity)) (by positivity)

theorem cube {a : ℝ} (hd : 0 < d) (ha : 0 ≤ a)
    (z : (Fin r → Bool) → I → ℝ) (u : (Fin r → Bool) → J → ℝ)
    (L : Fin r → Matrix J I ℝ) (hz : ∀ x, z x ⬝ᵥ z x = 1) (hu : ∀ x, u x ⬝ᵥ u x = 1)
    (hl : ∀ j v, (L j *ᵥ v) ⬝ᵥ (L j *ᵥ v) ≤ a * (v ⬝ᵥ v))
    (he : ∀ x j, L j *ᵥ z x = (if x j then (-1:ℝ) else 1) • u x) :
    (r:ℝ)^(2*d) ≤
      (min (Fintype.card I) (Fintype.card J):ℝ) * (2*(d:ℝ)*r*a)^d := by
  apply (cube_strong ha z u L hz hu hl he d).trans
  have h : (d:ℝ) ≤ 2 * d := by linarith only [Nat.cast_pos (α := ℝ) |>.mpr hd]
  gcongr

end LogRank.Halo

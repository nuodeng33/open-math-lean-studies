module

public import LogRank.PhotonSpectrumLog

/-! A completed square in the two eigenbases, including an explicit maximizer. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Photon

open Finset Matrix Real StatePick
open scoped Classical

variable {I : Type} [Fintype I] {A B : Matrix I I ℝ}
variable (V : View A) (W : View B)

def coordinates (H : Matrix I I ℝ) : Matrix I I ℝ := V.Oᵀ * H * W.O

def optimum (t : ℝ) : Matrix I I ℝ :=
  Matrix.of fun i j => V.d i * changeBasis V W i j / (W.d j + t * V.d i)

private theorem trace_linear (H : Matrix I I ℝ) :
    (A * H).trace =
      ∑ z : I × I, V.d z.1 * changeBasis V W z.1 z.2 * coordinates V W H z.1 z.2 := by
  have hx : V.Oᵀ * H * V.O = coordinates V W H * (changeBasis V W)ᵀ := by
    rw [coordinates, change_transpose, changeBasis, ← Matrix.mul_assoc,
      Matrix.mul_assoc (V.Oᵀ * H), W.left, Matrix.mul_one]
  rw [trace_basis V, hx, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [Matrix.mul_apply, Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [transpose_apply]
  ring

private theorem trace_square_left (H : Matrix I I ℝ) :
    (A * (H * Hᵀ)).trace =
      ∑ z : I × I, V.d z.1 * (coordinates V W H z.1 z.2)^2 := by
  have hx : V.Oᵀ * (H * Hᵀ) * V.O =
      coordinates V W H * (coordinates V W H)ᵀ := by
    rw [coordinates, transpose_mul, ← Matrix.mul_assoc (V.Oᵀ * H * W.O) W.Oᵀ,
      Matrix.mul_assoc (V.Oᵀ * H) W.O W.Oᵀ,
      W.left, Matrix.mul_one, transpose_mul, transpose_transpose]
    simp only [Matrix.mul_assoc]
  rw [trace_basis V, hx, Fintype.sum_prod_type]
  simp only [Matrix.mul_apply, transpose_apply, Finset.mul_sum, sq]

private theorem trace_square_right (H : Matrix I I ℝ) :
    (B * (Hᵀ * H)).trace =
      ∑ z : I × I, W.d z.2 * (coordinates V W H z.1 z.2)^2 := by
  have ht : coordinates W V Hᵀ = (coordinates V W H)ᵀ := by
    simp only [coordinates, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  have h := trace_square_left W V Hᵀ
  rw [transpose_transpose, ht, Fintype.sum_prod_type] at h
  rw [Fintype.sum_prod_type_right]
  exact h

private theorem residual {d e t : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e)
    (ht : 0 < t) (x y : ℝ) :
    2 * (d*x*y) - e*y^2 - t*(d*y^2) + (e+t*d)*(y-d*x/(e+t*d))^2 =
        (d*x^2)^2 / (e*x^2 + t*(d*x^2)) := by
  rcases (add_nonneg he (mul_nonneg ht.le hd)).eq_or_lt with hz | hp
  · have hd' : d = 0 := by
      by_contra h
      exact (add_pos_of_nonneg_of_pos he (mul_pos ht (hd.lt_of_ne (Ne.symm h)))).ne hz
    have he' : e = 0 := by simp only [hd', mul_zero, add_zero] at hz; exact hz.symm
    simp [hd', he']
  by_cases hx : x = 0
  · simp only [hx, mul_zero, zero_div, sub_zero]
    ring
  rw [show e*x^2 + t*(d*x^2) = (e+t*d)*x^2 by ring]
  rw [sub_sub, ← mul_assoc t d, ← add_mul]
  generalize e + t*d = c at hp ⊢
  field_simp
  ring

theorem variational_identity (H : Matrix I I ℝ) (t : ℝ) (ht : 0 < t) :
    2 * (A * H).trace - (B * (Hᵀ * H)).trace - t * (A * (H * Hᵀ)).trace +
      (∑ z : I × I, (W.d z.2 + t * V.d z.1) *
        (coordinates V W H z.1 z.2 - optimum V W t z.1 z.2)^2) =
      ∑ z, (lhs V W z)^2 / (rhs V W z + t * lhs V W z) := by
  rw [trace_linear V W, trace_square_right V W, trace_square_left V W,
    Finset.mul_sum, Finset.mul_sum, ← sum_sub_distrib, ← sum_sub_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  exact residual (V.nn _) (W.nn _) ht (changeBasis V W z.1 z.2) (coordinates V W H z.1 z.2)

theorem variational (H : Matrix I I ℝ) (t : ℝ) (ht : 0 < t) :
    2 * (A * H).trace - (B * (Hᵀ * H)).trace - t * (A * (H * Hᵀ)).trace ≤
      ∑ z, (lhs V W z)^2 / (rhs V W z + t * lhs V W z) := by
  rw [← variational_identity V W H t ht]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ =>
    mul_nonneg (add_nonneg (W.nn _) (mul_nonneg ht.le (V.nn _))) (sq_nonneg _))

theorem variational_max (t : ℝ) (ht : 0 < t) :
    ∃ H : Matrix I I ℝ,
      2 * (A * H).trace - (B * (Hᵀ * H)).trace - t * (A * (H * Hᵀ)).trace =
        ∑ z, (lhs V W z)^2 / (rhs V W z + t * lhs V W z) := by
  let H := V.O * optimum V W t * W.Oᵀ
  have he : coordinates V W H = optimum V W t := by
    dsimp only [coordinates, H]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, V.right, Matrix.one_mul,
      Matrix.mul_assoc, W.right, Matrix.mul_one]
  refine ⟨H, ?_⟩
  simpa only [he, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, sum_const_zero, add_zero]
    using variational_identity V W H t ht

end LogRank.Photon

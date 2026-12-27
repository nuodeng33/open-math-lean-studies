module

public import LogRank.SignMoments

/-!
Clipping each signed projection leaves two error factorizations.
The rows of both new factorizations have squared norm at most one.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SignTest

open Finset
variable {I : Type} [Fintype I] [DecidableEq I] {a : I → ℝ}

def clip (x : ℝ) := if |x| ≤ 8 then x else 0

theorem clip_bounds (x : ℝ) :
    |clip x| ≤ 8 ∧ (clip x)^2 ≤ x^2 ∧ 64*(x-clip x)^2 ≤ x^4 := by
  unfold clip
  split
  · rename_i h
    exact ⟨h,le_rfl,by simp; positivity⟩
  rename_i h
  have hh := pow_le_pow_left₀ (by norm_num) (le_of_not_ge h) 2
  rw [sq_abs] at hh
  refine ⟨by norm_num,by simpa using sq_nonneg x,?_⟩
  nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg x)]

def norm (I : Type) [Fintype I] [DecidableEq I] := Real.sqrt (Fintype.card (I → Bool))

theorem norm_pos (I : Type) [Fintype I] [DecidableEq I] : 0 < norm I := by
  unfold norm
  positivity

def Ball (a : I → ℝ) := ∑ i, a i ^ 2 ≤ 1

theorem scaled {v : (I → Bool) → ℝ} (h : (∑ e, v e^2) ≤ (Fintype.card (I → Bool):ℝ)) :
    Ball (fun e => v e/norm I) := by
  have hp : 0 < (Fintype.card (I → Bool):ℝ) := by positivity
  unfold Ball norm
  simp_rw [div_pow,Real.sq_sqrt hp.le]
  simp only [div_eq_mul_inv,← sum_mul]
  rw [← div_eq_mul_inv,div_le_iff₀ hp,one_mul]
  exact h

theorem energy (ha : Ball a) :
    (∑ e, probe univ a e^2) ≤ (Fintype.card (I → Bool):ℝ) := by
  rw [second]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) ha

theorem main_ball (ha : Ball a) : Ball (fun e => probe univ a e/norm I) :=
  scaled (energy ha)

theorem clip_ball (ha : Ball a) : Ball (fun e => clip (probe univ a e)/norm I) :=
  scaled ((sum_le_sum fun _ _ => (clip_bounds _).2.1).trans (energy ha))

theorem tail_ball (ha : Ball a) :
    Ball (fun e => (4*(probe univ a e-clip (probe univ a e)))/norm I) := by
  apply scaled
  have hx := sum_le_sum (s := univ) (fun e _ => (clip_bounds (probe univ a e)).2.2)
  rw [← mul_sum] at hx
  have hy := hx.trans (fourth _ _)
  have ht := pow_le_pow_left₀ (show 0 ≤ ∑ i, a i^2 from sum_nonneg fun i _ => sq_nonneg _)
    (show _ ≤ (1:ℝ) from ha) 2
  rw [one_pow] at ht
  simp only [mul_pow,← mul_sum]
  linarith only [hy,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ)
    (Fintype.card (I → Bool))),Nat.cast_nonneg (α := ℝ) (Fintype.card (I → Bool))]

end LogRank.SignTest

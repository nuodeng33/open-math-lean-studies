module

public import LogRank.TraceCoverKernel

/-! Mean squared error enters once, independent of the number of discarded coordinates. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.TraceCover

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q n r k h d m u l g a : ℕ}
open Angle Real
variable [Fintype X] [Fintype Y] [Fintype Z]
variable {t b c : ℝ} {f : X → Y → Bool} {z : X → Z → ℝ}

variable [Fintype I] {p : X → ℝ} {w : X → I → ℝ}

theorem loss_bound {s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (d : ℕ) :
    d * (1 - truncExp d s / exp t) ≤ s + d*(t-s) := by
  have hd : 0 ≤ (d:ℝ) := by positivity
  have h₁ := (trunc_tail hs d).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hst) hs)
  have h₂ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (s-t)) (Real.exp_pos t).le
  rw [exp_sub,div_mul_cancel₀ _ (Real.exp_pos t).ne'] at h₂
  field_simp
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hd]

theorem loss (hp : Paths.Mass p) (ht : 0 ≤ t) (hw : ∀ x, w x ⬝ᵥ w x ≤ z x ⬝ᵥ z x) (d : ℕ) :
    d * (1 - (shortGram p z w t d).trace) ≤
      t * ∑ x, p x * (w x ⬝ᵥ w x + d*(z x ⬝ᵥ z x - w x ⬝ᵥ w x)) := by
  rw [← hp.2,Matrix.trace,← sum_sub_distrib,Finset.mul_sum,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [diag_apply,diagonal hp.1]
  have h := loss_bound (mul_nonneg ht (nn (w i))) (mul_le_mul_of_nonneg_left (hw i) ht) d
  convert mul_le_mul_of_nonneg_left h (hp.1 i) using 1 <;> ring

theorem small_of_loss [Nonempty X] (ht : 0 ≤ t) (hd : 0 < d)
    (h : (base t z - base t w).PosSemidef) (hw : ∀ x, w x ⬝ᵥ w x ≤ z x ⬝ᵥ z x)
    (ha : Fintype.card I ≤ a)
    (hb : 8*t * (∑ x, fair X x * (w x ⬝ᵥ w x + d*(z x ⬝ᵥ z x - w x ⬝ᵥ w x))) ≤ d) :
    Small t z ((a+1)^d) := by
  refine ⟨_,lower (fair X) ht h d, (rank _ _ _ _ _).trans (Nat.pow_le_pow_left (by omega) d),?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < (d:ℝ) by exact_mod_cast hd)
  linarith only [loss (fair_law X) ht hw d,hb]

end LogRank.TraceCover

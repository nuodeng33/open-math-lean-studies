module

public import LogRank.CanopyStake

/-! Trade the trace of a tensor test against its worst response under one more input. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Canopy

open Finset Real
open scoped Classical
open Matrix Moment Compression
variable {H J X Y Z : Type} [Fintype H] [Fintype J] [Fintype Z]
    {U V : Finset X} {T W : Finset Y} {K : ℕ} {c R δ L : ℝ}


variable {k n d e g p q m : ℕ}

def rate (b : ℝ) (n : ℕ) : ℝ := 6^n / b^n * b

theorem rate_nonneg {b : ℝ} (hb : 0 < b) (n : ℕ) : 0 ≤ rate b n := by
  unfold rate
  positivity

theorem rating {a b t A B M F u v : ℝ}
    (hb : 0 < b) (hR : 0 < R)
    (hs : a*b^n ≤ R*b) (hm : 0 ≤ M) (hF : 0 ≤ F)
    (hA : A ≤ M*a/R) (hB : B ≤ M*b)
    (hu : u^n ≤ A * F) (hv : v^n ≤ B * F)
    (ht : 0 ≤ t) (ht' : t ≤ 2*u + 4/b*v) :
    t^n ≤ M * (rate b n * F) := by
  have h₁ : u^n ≤ M*b/b^n * F := by
    apply hu.trans
    apply mul_le_mul_of_nonneg_right _ hF
    apply hA.trans
    rw [div_le_div_iff₀ hR (by positivity),mul_assoc,mul_assoc,mul_comm b R]
    exact mul_le_mul_of_nonneg_left hs hm
  have h₂ : (v/b)^n ≤ M*b/b^n * F := by
    rw [div_pow,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hv.trans (mul_le_mul_of_nonneg_right hB hF)) (by positivity)
  have he : t ≤ 6 * max u (v/b) := by
    rw [div_mul_eq_mul_div,mul_div_assoc] at ht'
    linarith only [ht',le_max_left u (v/b),le_max_right u (v/b)]
  refine (pow_le_pow_left₀ ht he n).trans ?_
  rw [mul_pow]
  have h₃ : max u (v/b) ^ n ≤ M*b/b^n * F := by
    rcases le_total u (v/b) with hu' | hu'
    · rw [max_eq_right hu']; exact h₂
    rw [max_eq_left hu']; exact h₁
  exact (mul_le_mul_of_nonneg_left h₃ (by positivity : (0:ℝ) ≤ 6^n)).trans_eq
    (by unfold rate;ring)

end LogRank.Canopy

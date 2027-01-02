module

public import LogRank.QuartzMatch

/-! Fit the expanded set of marked slots to the original rank descent tolerance. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Quartz

open Finset Real
open scoped Classical
open Matrix Jet Moment Compression MatchScale
variable {d h t a e : ℕ}
variable {H L Z Y : Type} [Fintype H] [Fintype L] [Fintype Z]
    {Q : Matrix Z (H × L) ℝ} {V : Finset Y}
variable {P : Matrix (Frost.Words H L d a) (Frost.Words H L d a) ℝ}

private theorem price_eq (t d h a : ℕ) :
    (1:ℝ)/((t^h:ℕ):ℝ)^((2*d+4)*(d*a)) = 1/(t:ℝ)^((2*d+4)*(d*(h*a))) := by
  rw [Nat.cast_pow,← pow_mul]
  congr 2
  ring

theorem paired_fit (C : Frost.Witness Q d t V) (hQ : Contractive Q)
    (hR : Room d e t) (hd : d ≤ h) (hl : 256*h ≤ length d)
    (ha : (t^d)^2 ≤ a) (hp : Quartz.Smooth Q d t h a P) (i : V) :
    ∃ k, en (pair (mono (C.v i) (length d*(d*a))) (mono (C.w i) (length d*(d*a))) -
       Pᵀ *ᵥ k) + Frost.slack (d*a) * en k ≤ 2/2^(d*a) := by
  obtain ⟨k,hk,hu⟩ := complete (Q := Q) (B := C.B i) hR.order hd hl hQ
    (C.left i) (C.right i) (C.short_trans i) (C.apply_left i) (C.apply_right i)
    (fun a b => congrFun (C.lift i) (a,b)) (by have := hR.large; omega) (C.budget i) ha
  have hh : Shrink (Quartz.detector d h Q a)ᵀ (Frost.ridge d (t^h) (d*a)) P := by
    rw [Frost.ridge,price_eq]
    exact hp
  rw [← pure_eq]
  refine ⟨_,Frost.poly_fit hh ?_ hu ?_⟩
  · rw [pure_eq,en_pair,en_mono,en_mono,show en (C.v i) = 1 from C.left i,
      show en (C.w i) = 1 from C.right i,one_pow,one_mul]
  rw [price_eq]
  have h₁ := mul_le_mul_of_nonneg_left hk
    (by positivity : 0 ≤ 1/(t:ℝ)^((2*d+4)*(d*(h*a))))
  have h₂ : d*a ≤ d*(h*a) := Nat.mul_le_mul_left d
    (Nat.le_mul_of_pos_left _ (by have := hR.order; omega))
  exact (h₁.trans (match_cost hR (h*a))).trans (one_div_le_one_div_of_le
    (by positivity) (pow_le_pow_right₀ (by norm_num) h₂))

end LogRank.Quartz

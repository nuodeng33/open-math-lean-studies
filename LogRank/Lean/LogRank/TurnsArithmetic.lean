module

public import LogRank.TurnsCut

/-! How the integer rank bound improves after one more message. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Turns

open Finset Real
open scoped Classical
variable {X Y U V : Type} {a b k m n d r s t w : ℕ} {f : X → Y → Bool}

/-- One rank cut, with room for a residual constant column. -/
theorem step_arithmetic (hb : 0 < b) (hd : 2*b*(d+1) ≤ w)
    (hr : height r ≤ w) (hu : r * height r ≤ b^(m+1) * w^2)
    (hs : s ≤ r)
    (hc : (w:ℝ)/(r+1)*s ≤ d+1+(w:ℝ)/(r+1)) :
    s * height s ≤ b^m * w^2 := by
  have hw : 2 ≤ w := by
    have h := Nat.mul_le_mul (show 2 ≤ 2*b by omega) (show 1 ≤ d+1 by omega)
    omega
  by_cases hz : s ≤ 2
  · apply (Nat.mul_le_mul hz ((height_mono hs).trans hr)).trans
    exact (Nat.mul_le_mul_right _ hw).trans
      (by rw [sq]; exact Nat.le_mul_of_pos_left _ (by positivity))
  have h₁ : w*s ≤ (d+1)*(r+1)+w := by
    have h : (w:ℝ)*s ≤ (d+1)*(r+1)+(w:ℝ) := by
      field_simp at hc
      linarith only [hc]
    exact_mod_cast h
  have h₂ : 2*b*w*s ≤ w*(r+1)+2*b*w := calc
    _ = 2*b*(w*s) := by ring
    _ ≤ 2*b*((d+1)*(r+1)+w) := Nat.mul_le_mul_left _ h₁
    _ = 2*b*(d+1)*(r+1)+2*b*w := by ring
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_right _ hd) _
  have h₃ : b*s ≤ r := by
    have ht : 2*b*s ≤ r+1 + 2*b := by
      apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < w)
      linarith only [h₂]
    rw [Nat.mul_assoc] at ht
    have hl := Nat.mul_le_mul_left b (show 3 ≤ s by omega)
    omega
  apply Nat.le_of_mul_le_mul_left _ hb
  rw [← mul_assoc]
  rw [pow_succ',mul_assoc] at hu
  exact (Nat.mul_le_mul h₃ (height_mono hs)).trans hu

end LogRank.Turns

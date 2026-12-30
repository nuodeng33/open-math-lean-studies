module

public import LogRank.BracketScale

/-! A linear exponent in dimension and word length pays for the
whole list of directions and all simultaneous binary words. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Bracket

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture
variable {X Y Z E I : Type} {f : X → Y → Bool} {a b d h k m n r s t : ℕ}
open Echo
variable {W W' : Submodule ℝ (Y → ℝ)} {S P : Finset Y} {v w : Y → ℝ}


theorem width_paid (hr : 2 ≤ r) (hk : k ≤ r) (hs : s ≤ r) :
    2*width (64*r) s k + 1 ≤ r^14 := by
  have h₀ : 1 ≤ r^3 := Nat.one_le_pow _ _ (by omega)
  have h₁ : bits (64*r) k ≤ 196*r^3 := by
    have he : 64*r+1 ≤ 65*r := by omega
    have hb := Nat.mul_le_mul he (pow_bound hk)
    change (64*r+1)*power k+1 ≤ 196*r^3
    nlinarith only [hb,h₀]
  have h₂ := Nat.mul_le_mul hs h₁
  have h₃ : r ≤ r^4 := by
    simpa using (Nat.pow_le_pow_right (by omega : 0 < r) (by decide : 1 ≤ 4))
  have h₄ : 1024 ≤ r^10 := (Nat.pow_le_pow_left hr 10 : 2^10 ≤ _)
  unfold width
  nlinarith only [h₂,h₃,hr,hk,Nat.mul_le_mul_right (r^4) h₄]

theorem amount_paid (hr : 2 ≤ r) (hk : k ≤ r) (hs : s ≤ r) :
    amount (64*r) s k ≤ r^(28*k) := by
  have h := width_paid hr hk hs
  rw [amount,breadth,show 28*k = 14*k+14*k by omega,pow_add,pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left h _)

theorem rate_paid (hr : 2 ≤ r) : rate (64*r) ≤ r^9 := by
  have hh : 256 ≤ r^8 := (Nat.pow_le_pow_left hr 8 : 2^8 ≤ _)
  unfold rate
  nlinarith only [hr,Nat.mul_le_mul_right r hh]

theorem cost_paid (hr : 2 ≤ r) (hk : k ≤ r) (hs : s ≤ r) (ht : t ≤ r) :
    countCost (64*r) s k t ≤ r^(28*k+t+(3+9*t+1)) := by
  have hh : 2*(2*s) ≤ r^3 := by nlinarith only [Nat.mul_le_mul_right r (Nat.pow_le_pow_left hr 2),hs]
  rw [countCost,bill,pow_add,pow_add _ (28*k),pow_add _ (3+9*t),pow_add _ 3,pow_mul _ 9,pow_one]
  exact Nat.mul_le_mul (Nat.mul_le_mul (amount_paid hr hk hs) (Nat.pow_le_pow_left hr _))
    (Nat.mul_le_mul (Nat.mul_le_mul hh (Nat.pow_le_pow_left (rate_paid hr) _)) ht)

end LogRank.Bracket

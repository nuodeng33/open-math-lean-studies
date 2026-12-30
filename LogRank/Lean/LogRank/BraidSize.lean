module

public import LogRank.BracketPrice

/-! For rank at least 64, both one-sided errors together cost a linear
exponent in the number of score directions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Braid

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture Greedy Echo
variable {X Y Z I E : Type} {f : X → Y → Bool} {a b d h k m n r s t u : ℕ}
variable {W : Submodule ℝ (Y → ℝ)} {v w : Y → ℝ} {A B : Finset Y}

open LogRank.Bracket

def scale (r : ℕ) := 8*(r+1)^2

theorem scale_le (hr : 64 ≤ r) : scale r ≤ r^3 := by
  have he : (r+1)^2 ≤ (2*r)^2 := Nat.pow_le_pow_left (by omega) _
  unfold scale
  nlinarith only [he,Nat.mul_le_mul_right (r^2) hr]

theorem width_le (hr : 64 ≤ r) (hk : k ≤ r) (hs : s ≤ r^3) :
    2*width (64*r^3) s k + 1 ≤ r^10 := by
  have h₀ : 1 ≤ r^3 := Nat.one_le_pow _ _ (by omega)
  have h₁ : bits (64*r^3) k ≤ 196*r^5 := by
    have he : 64*r^3+1 ≤ 65*r^3 := by omega
    have hb := Nat.mul_le_mul he (pow_bound hk)
    change (64*r^3+1)*power k+1 ≤ 196*r^5
    nlinarith only [hb,Nat.one_le_pow 5 r (by omega)]
  have h₂ := Nat.mul_le_mul hs h₁
  have h₃ : r ≤ r^8 := by
    simpa using (Nat.pow_le_pow_right (by omega : 0 < r) (by decide : 1 ≤ 8))
  have h₄ : 4096 ≤ r^2 := (Nat.pow_le_pow_left hr 2 : 64^2 ≤ _)
  unfold width
  nlinarith only [h₂,h₃,hr,hk,Nat.mul_le_mul_right (r^8) h₄]

theorem amount_le (hr : 64 ≤ r) (hk : k ≤ r) (hs : s ≤ r^3) :
    amount (64*r^3) s k ≤ r^(20*k) := by
  have h := width_le hr hk hs
  rw [amount,breadth,show 20*k = 10*k+10*k by omega,pow_add,pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left h _)

theorem bill_le (hr : 64 ≤ r) (ht : t ≤ r) : bill r (scale r) t ≤ r^(5+2*t) := by
  have h : Bracket.rate r ≤ r^2 := by unfold Bracket.rate; nlinarith
  have hs : 2*scale r ≤ r^4 := by
    nlinarith only [scale_le hr,Nat.mul_le_mul_right (r^3) hr]
  rw [bill,mul_right_comm,pow_add,pow_mul,show r^5 = r^4*r by ring]
  exact Nat.mul_le_mul (Nat.mul_le_mul hs ht) (Nat.pow_le_pow_left h _)

end LogRank.Braid

module

public import LogRank.FrontierDown
public import LogRank.FrontierPotential

/-! Small ranks stop at linear times logarithmic cost. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Frontier

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Sample
variable {a j s u v N L D : ℕ}


def endCost (n : ℕ) := 200*(n+1)*width n

theorem base_bound (n : ℕ) : base n ≤ 2^(10+2*height n) := by
  have hp : n+1 ≤ 2^height n := lt_two_height n
  rw [base,pow_add,mul_comm 2, pow_mul]
  exact Nat.mul_le_mul_left 1024 (Nat.pow_le_pow_left hp _)

theorem base_height (n : ℕ) : height (base n) ≤ 2*width n := by
  have he := log_order (base_bound n)
  unfold width height
  unfold height at he
  omega

theorem cheap (hc : k ≤ 2^n) (hk : k ≤ base n) :
    8*height k*(Evasive.fee 8 n+height k)+2 ≤ endCost n := by
  have ha := (height_mono hk).trans (base_height n)
  have hh : Evasive.fee 8 n+height k ≤ 11*(n+1) := by
    have := log_order hc
    unfold Evasive.fee height
    omega
  have hw := width_lb n
  have hq : 0 < (n+1)*width n := Nat.mul_pos (Nat.succ_pos _) (by omega)
  apply le_trans (Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left 8 ha) hh) 2)
  unfold endCost
  nlinarith only [hq]

theorem fee_small (n : ℕ) : 3*width n ≤ endCost n := by
  unfold endCost
  exact Nat.mul_le_mul_right _ (by omega)

theorem tag (n : ℕ) : cap n+1 ≤ 2^(height n+7) := by
  have := lt_two_height n
  unfold cap
  rw [pow_add]
  omega

theorem tier_bound (n : ℕ) : 2*(base n+1) ≤ 2^(2*height n+12) := by
  have he := base_bound n
  rw [pow_add] at he
  rw [pow_add]
  have := Nat.two_pow_pos (2*height n)
  omega

end LogRank.Frontier

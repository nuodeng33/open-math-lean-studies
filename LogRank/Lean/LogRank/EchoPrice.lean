module

public import LogRank.EchoReduced
public import LogRank.EchoFiber
public import LogRank.EchoSize

/-! Pay for arbitrary post hoc choices of a subspace with a
linear number of powers of the selected rank. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Echo

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture
variable {X Y Z E I : Type} {f : X → Y → Bool} {a b d h k m n r s t : ℕ}


private theorem scale (hr : 2 ≤ r) (hs : s ≤ r) :
    length r (2*s)+1 ≤ r^7 := by
  have h1 : 4*s*(r+1) ≤ 6*r^2 := by
    have h := Nat.mul_le_mul hs (show 2*(r+1) ≤ 3*r by omega)
    nlinarith
  have h2 : 2*(2*r+1) ≤ 5*r := by omega
  have h3 : 1 ≤ r^3 := Nat.one_le_pow 3 r (by omega)
  have h4 : 16 ≤ r^4 := (Nat.pow_le_pow_left hr 4 : 2^4 ≤ _)
  have h5 := Nat.mul_le_mul h1 h2
  unfold length
  nlinarith only [h3,h5,Nat.mul_le_mul_right (r^3) h4]

theorem allowance (hr : 2 ≤ r) (hs : s ≤ r) :
    2*charge r s k ≤ r^(4+7*k) := by
  have hl : 4*s ≤ r^4 := by
    have ht : 4 ≤ r^3 := by have := Nat.pow_le_pow_left hr 3; norm_num at this;omega
    nlinarith only [Nat.mul_le_mul ht hs]
  rw [charge,← mul_assoc,show 2*(2*s) = 4*s by ring,pow_add,pow_mul]
  exact Nat.mul_le_mul hl (Nat.pow_le_pow_left (scale hr hs) _)

theorem fee_bound (hr : 2 ≤ r) :
    fee r k ≤ r^(4+7*k) := by
  have hl : 8*r ≤ r^4 := by
    have ht := Nat.pow_le_pow_left hr 3
    nlinarith only [Nat.mul_le_mul_right r ht]
  rw [fee,price,← mul_assoc,show 2*(2*(2*r)) = 8*r by ring,pow_add,pow_mul]
  exact Nat.mul_le_mul hl (Nat.pow_le_pow_left (scale hr le_rfl) _)

theorem strip_rate {A X : ℕ} (hr : 2 ≤ r)
    (h : A*r^(4+8*k) ≤ r^(4+7*k)*X) : A*r^k ≤ X := by
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < r^(4+7*k))
  rw [mul_assoc,← pow_add,show k+(4+7*k)=4+8*k by omega,mul_comm X]
  exact h

end LogRank.Echo

module

public import LogRank.AxisUpper

/-! Polynomial slack and a doubly exponentially small exceptional fraction at the same scale as the four-input example. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Axis

open Finset Matrix Module Switchboard LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s q a b c d h k m n r p : ℕ}


def arity (k : ℕ) := 2^(2*k+13)

theorem plenty (k : ℕ) : 2*fan (2^k) ≤ arity k ∧ target (2^k) ≤ 2^(k+7) := by
  rw [arity,pow_add _ (2*k),pow_mul',pow_add _ k 7]
  have hh : ∀ x : ℕ, 1 ≤ x → 2*fan x ≤ x^2*8192 ∧ target x ≤ x*128 := by
    intro x hx
    unfold fan target
    constructor <;> nlinarith
  exact hh _ (Nat.two_pow_pos _)

theorem charge (hk : 128 ≤ k) : width k * arity k * target (2^k) ≤ 2^(5*k) := by
  apply (Nat.mul_le_mul_left _ (plenty k).2).trans
  rw [width,arity,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem rank_bill (hk : 128 ≤ k) :
    width k * arity k * 2^(131331*scale k) ≤ 2^(131332*scale k) := by
  rw [width,arity,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold scale
  omega

theorem size_relation (k : ℕ) :
    2^(131332*scale k) = ((2:ℕ)^k)^2203385331712 := by
  rw [← pow_mul]
  congr 1
  unfold scale
  omega

end LogRank.Axis

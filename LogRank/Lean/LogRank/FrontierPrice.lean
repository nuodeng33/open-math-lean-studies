module

public import LogRank.FrontierTraining

/-! The unordered observations save the full logarithm of the size of the selected sublist. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Frontier

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Sample
variable {a j s u v N L D : ℕ}


def lost (n a : ℕ) := n - Nat.log 2 a

theorem price (ha : n+1 ≤ a) (hac : a ≤ 2^n)
    (hh : (lost n a+5)*a ≤ c*(a-j)) :
    ((2^n+1)*(2^n+1) * (2^n).choose a)*2^a ≤ (2^c)^(a-j) := by
  have h₁ : 2^n+1 ≤ 2^a := by
    have hx : 2^(n+1) ≤ 2^a := Nat.pow_le_pow_right (by decide) ha
    rw [pow_succ] at hx
    have := Nat.two_pow_pos n
    omega
  have h₂ : 2^n ≤ 2^(lost n a)*a := by
    have h := Nat.log_mono_right (b := 2) hac
    rw [Nat.log_pow (by decide)] at h
    apply le_trans _ (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (by omega : a ≠ 0)))
    rw [lost,← pow_add,Nat.sub_add_cancel h]
  have h₃ : (2^n).choose a ≤ 4^a*(2^lost n a)^a := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (show 0 < a by omega) : 0 < a^a)
    refine (FourTree.choose_price _ _).trans ?_
    rw [mul_assoc,← mul_pow (2 ^ lost n a) a]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₂ _)
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul h₁ h₁) h₃)).trans
  calc
    _ = (2^(lost n a+5))^a := by
      rw [pow_add,mul_pow,show (4:ℕ) = 2^2 from rfl,← pow_mul,← pow_mul 2 5,← pow_mul 2 (lost n a)]
      ring
    _ ≤ _ := by rw [← pow_mul,← pow_mul];exact Nat.pow_le_pow_right (by decide) hh

end LogRank.Frontier

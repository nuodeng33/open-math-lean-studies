module

public import LogRank.ChoiceLocalTree

/-! Account for the logarithmic rank consumed by selectors and preserve the squared bit-length factor of the fourth-power bound. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ChoiceLocal

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle SlotEntropy PairLaw SlotMove SlotMix SlotVariance PairBlock ChoiceWeight
open scoped Kronecker
variable {D T : Type} {s j ℓ : ℕ} {M t ε p : ℝ}

theorem fit (hd : d+408*2^h = Nat.log 2 r) (hr : 1024*2^h ≤ Nat.log 2 r) :
    320 ≤ d ∧ height r ≤ 2*(d+1) ∧ r ≠ 0 := by
  have hx : 0 < 2^h := by positivity
  unfold height
  refine ⟨by omega,by omega,?_⟩
  intro g
  rw [g,Nat.log_zero_right] at hr
  omega

theorem relative (hd : d+408*2^h = Nat.log 2 r) (hr : 1024*2^h ≤ Nat.log 2 r) :
    demand r ≤ 2^(408*2^h+3)*demand (2^d) := by
  have h₁ : r+1 ≤ 2^(408*2^h+1)*(2^d+1) := by
    apply (lt_two_height r).trans_le
    rw [show height r = (408*2^h+1)+d by unfold height; omega,pow_add]
    exact Nat.mul_le_mul_left _ (Nat.le_succ _)
  have h₂ : height (r+1) ≤ 2*height (2^d+1) := by
    have hv := (fit hd hr).2.1
    have hx := height_succ r
    have hw := height_mono (show 2^d ≤ 2^d+1 by omega)
    rw [binary] at hw
    unfold height at hv hx hw ⊢
    omega
  refine (Nat.mul_le_mul h₁ (Nat.pow_le_pow_left h₂ 2)).trans_eq ?_
  rw [mul_pow,mul_mul_mul_comm,← pow_add]
  rfl

theorem threshold (hn : 16 ≤ n)
    (hd : d+408*2^h = Nat.log 2 r) (hr : 1024*2^h ≤ Nat.log 2 r)
    (hu : 2^d < limit (n+1)) (hk : 2^(408*2^h+121)*k^4 ≤ demand r) :
    k ≤ letters n/2^12 := by
  have hl := hk.trans ((relative hd hr).trans (Nat.mul_le_mul_left _ (at_cap hn hu)))
  rw [← mul_assoc,← pow_add] at hl
  rw [Nat.le_div_iff_mul_le (by positivity)]
  apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^(408*2^h+3+70))
  apply le_trans _ hl
  rw [mul_comm k,mul_pow,← pow_mul,← mul_assoc,← pow_add]

end LogRank.ChoiceLocal

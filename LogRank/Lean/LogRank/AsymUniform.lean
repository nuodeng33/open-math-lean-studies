module

public import LogRank.AsymWindow

/-! A rank-only depth estimate with an absolute error term for all positive change budgets. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Asym

open Finset Real
open scoped Classical
open LogRankConjecture
variable {X Y Z : Type} {a b c d j k m n p q r s t u v B C : ℕ} {f : X → Y → Bool}

open Turns

theorem extra_ge (k r : ℕ) : k ≤ extra k r := by
  have ha : k ≤ 1140000*k := by omega
  exact (ha.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))).trans (Nat.le_add_left _ _)

private theorem sum_bits (hk : 2 ≤ k) (r : ℕ) :
    Turns.price k r + 1 ≤ 2^(height r/k+3500200*extra k r) := by
  have hp := (price_le (schedule_length hk _) (list hk r)).trans (schedule_sum hk _ _)
  let a := extra k r
  have h : k ≤ a := extra_ge k r
  have hh := h.trans (show a ≤ 2^a from Nat.lt_two_pow_self.le)
  have hx : 2^(3500000*a)+1 ≤ 2^(3500000*a+1) := by
    rw [pow_succ']
    have he : 1 ≤ 2^(3500000*a) := Nat.one_le_pow _ _ (by decide)
    omega
  have hs := hp.trans (Nat.mul_le_mul (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ hh)) hx)
  rw [← pow_add,← pow_add,← pow_add] at hs
  have hu : 0 < (2:ℕ)^(110+a+(height r/k+1)+(3500000*a+1)) := by positivity
  change _ ≤ 2^(height r/k+3500200*a)
  apply le_trans _ (Nat.pow_le_pow_right (by decide)
    (by omega : 110+a+(height r/k+1)+(3500000*a+1)+1 ≤ height r/k+3500200*a))
  rw [pow_succ']
  omega

/-- The constants are absolute. The schedules work at every positive
k, including k chosen after the rank is known. -/
theorem uniform (hk : 1 ≤ k) (r : ℕ) :
    Handles k r (cost k r) ∧ cost k r ≤ Turns.price k r + 1 ∧
    Turns.price k r + 1 ≤ 2^(height r/k+3500200*extra k r) := by
  by_cases h : 2 ≤ k
  · obtain ⟨h₁,h₂⟩ := of_list (schedule_length h _) (list h r)
    exact ⟨h₁,h₂,sum_bits h r⟩
  have he : k = 1 := by omega
  subst k
  obtain ⟨h₁,h₂⟩ := of_list (show [r].length = 1 from rfl) (Turns.one r)
  refine ⟨h₁,h₂,?_⟩
  have h₃ : Turns.price 1 r ≤ r := by simpa using price_le rfl (Turns.one r)
  rw [Nat.div_one]
  exact ((Nat.add_le_add_right h₃ 1).trans (lt_two_height r)).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))

theorem uniform_lower (hk : 1 ≤ k) (hr : 2*17^k ≤ r) :
    ((r:ℝ)+1)^(k:ℝ)⁻¹ ≤ 16*cost k r := by
  obtain ⟨X,_,_,f,_,hf,_,hard⟩ := tree_hard hk hr
  obtain ⟨P,he,hd,hc⟩ := (uniform hk r).1 X X f hf
  exact (hard P he hc).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd) (by positivity))

end LogRank.Asym

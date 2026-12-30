module

public import LogRank.AsymStrip
public import LogRank.TurnsLimit

/-! A rank compression uses the small loss as its multiplier. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Asym

open Finset Real
open scoped Classical
open LogRankConjecture
variable {X Y Z : Type} {a b c d j k m n p q r s t u v B C : ℕ} {f : X → Y → Bool}

open Turns

theorem Blocks.play (h : Blocks b B r) (hk : 2 ≤ k)
    (hc : 0 < c) (hlarge : B ≤ 2*c*(b+1)) (hr : r ≤ c^k) (hh : height r ≤ b) :
    Universal (schedule (k-2) (2*c*(b+1))) r := by
  intro X Y _ _ f hf
  have hu : b+1 ≤ 2*c*(b+1) := Nat.le_mul_of_pos_left _ (by positivity)
  refine Asym.stages _ h hc le_rfl hlarge _ hf (by omega) ?_
  apply (Nat.mul_le_mul hr (hh.trans (Nat.le_succ _))).trans
  have he : c^k = c^(k-2)*c^2 := by rw [← pow_add,Nat.sub_add_cancel hk]
  rw [he,mul_assoc,mul_pow,mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by decide))
    (Nat.le_self_pow (by decide) _))

/-- One list valid simultaneously in both orders and over every input type. -/
theorem Blocks.price (h : Blocks b B r) (hk : 2 ≤ k)
    (hc : 0 < c) (hlarge : B ≤ 2*c*(b+1)) (hr : r ≤ c^k) (hh : height r ≤ b) :
    Turns.price k r ≤ 2^110*k*c*(b+1) :=
  (price_le (schedule_length hk _) (h.play hk hc hlarge hr hh)).trans (schedule_sum hk c b)

end LogRank.Asym

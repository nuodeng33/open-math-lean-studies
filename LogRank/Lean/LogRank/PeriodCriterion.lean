module

public import LogRank.PeriodExtension

/-! A uniform log-rank criterion with a different observed color menu for each direction in a dense set. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Periods

open Finset Matrix Compression Moment
open scoped Classical
variable {X Y : Type} {n k p q t : ℕ}


def PolyObserved : Prop :=
  ∃ A p : ℕ, ∀ (X Y : Type) [Fintype X] [Fintype Y] [Nonempty Y] (f : X → Y → Bool),
    Realized f (A * height (bitMatrix f).rank ^ p)

theorem scale_up (A p l : ℕ) (hl : 1 ≤ l) :
    l ≤ (2*A+1)*l^(p+1) ∧ A*l^p + A*l^p ≤ (2*A+1)*l^(p+1) := by
  rw [add_mul,one_mul,mul_assoc 2]
  have he : 1*l^1 ≤ 1*l^(p+1) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hl (by omega))
  rw [pow_one,one_mul,one_mul] at he
  have ht := Nat.mul_le_mul_left A (Nat.pow_le_pow_right hl (by omega : p ≤ p+1))
  omega

theorem observed_of_claim (h : Claim) : PolyObserved := by
  obtain ⟨A,p,ha⟩ := claim_iff_polyCost.mp h
  refine ⟨2*A+1,p+1,fun X Y _ _ _ f => ?_⟩
  obtain ⟨hl,hc⟩ := scale_up A p _ (height_pos (bitMatrix f).rank)
  exact realize (ha X Y f) ((lt_two_height _).le.trans
    (Nat.pow_le_pow_right (by decide) hl)) hc

theorem claim_of_observed (h : PolyObserved) : Claim := by
  obtain ⟨A,p,ha⟩ := h
  obtain ⟨B,q,hb⟩ := grows_total ((fixed A).mul (input.pow p))
  apply claim_iff_polyCost.mpr
  refine ⟨B,q,fun X Y _ _ f => ?_⟩
  cases isEmpty_or_nonempty Y with
  | inl => exact ⟨.leaf false,funext fun _ => funext fun y => isEmptyElim y,Nat.zero_le _⟩
  | inr => exact (ha X Y f).compute.weaken (hb _ (height_pos _))

theorem claim_iff_observed : Claim ↔ PolyObserved :=
  ⟨observed_of_claim,claim_of_observed⟩

end LogRank.Periods

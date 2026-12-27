module

public import LogRank.ChargeMenus

/-! An integer invariant of a single table. The minimum is taken
over integer budgets admitting a finite decomposition at every
strictly positive product prior. No real infimum has to be attained. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open LogRankConjecture
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

def budget (f : X → Y → Bool) := sInf {L : ℕ | Fits f L}

theorem fits_min (f : X → Y → Bool) : Fits f (budget f) :=
  Nat.sInf_mem (s := {L : ℕ | Fits f L}) ⟨_,fits_of_computes (computes_min f)⟩

theorem budget_le (f : X → Y → Bool) : budget f ≤ detCommComplexity f :=
  Nat.sInf_le (s := {L : ℕ | Fits f L}) (fits_of_computes (computes_min f))

theorem protocol_le (f : X → Y → Bool) :
    detCommComplexity f ≤ totalBits (bitMatrix f).rank (budget f) :=
  (fits_min f).protocol.cost_le

theorem minimal_menu (f : X → Y → Bool) (b : Bool) :
    MenuBound f b (2^totalBits (bitMatrix f).rank (budget f)) :=
  (fits_min f).menu b

theorem budget_menu {f : X → Y → Bool} {d : ℕ} (h : ∀ b, MenuBound f b (2^d)) :
    budget f ≤ (d+1)*(height (bitMatrix f).rank+1) :=
  Nat.sInf_le (s := {L : ℕ | Fits f L}) (fits_of_menus h)

def PolyBudget : Prop := ∃ A t : ℕ, ∀ (X Y : Type) [Fintype X] [Fintype Y]
  [Nonempty X] [Nonempty Y] (f : X → Y → Bool),
    budget f ≤ A * height (bitMatrix f).rank ^ t

theorem totalBits_le {A t r c : ℕ} (h : c ≤ A * height r ^ t) :
    totalBits r c ≤ 6200*(A+2)*height r^(t+2) := by
  apply le_trans _ (price A t r)
  unfold totalBits blockBits payment expense Correlation.exponent
  rw [penalty_eq]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) le_rfl) le_rfl)) le_rfl

theorem claim_iff_budget : Claim ↔ PolyBudget := by
  rw [claim_iff_polyCost]
  constructor
  · rintro ⟨A,t,h⟩
    exact ⟨A,t,fun _ _ _ _ _ _ f => (budget_le f).trans (h _ _ f).cost_le⟩
  rintro ⟨A,t,h⟩
  refine ⟨6200*(A+2),t+2,fun X Y _ _ f => ?_⟩
  cases isEmpty_or_nonempty X with
  | inl _ => exact ⟨.leaf false,funext fun x => isEmptyElim x,Nat.zero_le _⟩
  | inr _ =>
    cases isEmpty_or_nonempty Y with
    | inl _ => exact ⟨.leaf false,funext fun _ => funext fun y => isEmptyElim y,Nat.zero_le _⟩
    | inr _ => exact (fits_min f).protocol.weaken (totalBits_le (h _ _ f))

end LogRank.Signal

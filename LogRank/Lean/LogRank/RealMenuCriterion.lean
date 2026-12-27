module

public import LogRank.RealMenu
public import LogRank.CriterionHalf

/-! A finite-library width formulation of the log-rank conjecture.
The side may depend on the table but is fixed before the target.
Every dictionary entry is a linear subspace and its readout
coefficients are unrestricted real numbers. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank

open RealMenu

variable {X Y : Type} [Fintype X] [Fintype Y] {q j : ℕ}

/-- Choose one orientation for the entire library. -/
def realMenuMin (f : X → Y → Bool) (q j : ℕ) : ℝ :=
  min (realMenuError f q j) (realMenuError (Function.swap f) q j)

theorem realMenuMin_le_iff (f : X → Y → Bool) (hj : 0 < j)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t < radius q) :
    realMenuMin f q j ≤ t ↔ StripLibrary f q j := by
  rw [realMenuMin,min_le_iff,realMenu_le_iff f hj ht ht',
    realMenu_le_iff (Function.swap f) hj ht ht']
  rfl

theorem realMenuMin_zero_iff (f : X → Y → Bool) (q : ℕ) (hj : 0 < j) :
    realMenuMin f q j = 0 ↔ StripLibrary f q j := by
  rw [← realMenuMin_le_iff f hj le_rfl (radius_pos q)]
  exact ⟨Eq.le,fun h => le_antisymm h
    (le_min (realMenu_nonneg f q hj) (realMenu_nonneg (Function.swap f) q hj))⟩

theorem realMenuMin_lt_iff (f : X → Y → Bool) (q : ℕ) (hj : 0 < j) :
    realMenuMin f q j < radius q ↔ StripLibrary f q j := by
  refine ⟨fun h => ?_,fun h => ((realMenuMin_zero_iff f q hj).mpr h).trans_lt (radius_pos q)⟩
  exact (realMenuMin_le_iff f hj
    (le_min (realMenu_nonneg f q hj) (realMenu_nonneg (Function.swap f) q hj)) h).mp le_rfl

/-- The uniform budget is measured in bits for the library index. -/
def PolyRealMenu : Prop :=
  ∃ A p : ℕ, ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
    let r := (bitMatrix f).rank
    realMenuMin f ((r+1)/2) (2^(A * height r ^ p)) = 0

/-- A positive tolerance depending only on the allowed dimension. -/
def PolyRealApprox : Prop :=
  ∃ A p : ℕ, ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
    let r := (bitMatrix f).rank
    realMenuMin f ((r+1)/2) (2^(A * height r ^ p)) < radius ((r+1)/2)

theorem claim_iff_real_menu : Claim ↔ PolyRealMenu := by
  constructor
  · intro hc
    obtain ⟨A,p,h⟩ := claim_iff_covers.mp hc
    refine ⟨A+1,p,fun X Y _ _ f => ?_⟩
    apply (realMenuMin_zero_iff f _ (Nat.two_pow_pos _)).mpr
    apply (stripLibrary_of_covers (h X Y f false) (h X Y f true)).mono le_rfl
    rw [← mul_two,← pow_succ,Nat.add_mul,one_mul]
    exact Nat.pow_le_pow_right (by decide)
      (Nat.add_le_add_left (one_le_pow₀ (height_pos _)) _)
  rintro ⟨A,p,h⟩
  apply PolyHalf.claim
  refine ⟨A,p,fun R X Y _ _ f hf => ?_⟩
  have hs := (realMenuMin_zero_iff f _ (Nat.two_pow_pos _)).mp (h X Y f)
  exact (hs.direction (Nat.two_pow_pos _)).mono le_rfl
    (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left A (Nat.pow_le_pow_left (height_mono hf) p)))

theorem claim_iff_real_approx : Claim ↔ PolyRealApprox := by
  rw [claim_iff_real_menu]
  constructor
  · rintro ⟨A,p,h⟩
    exact ⟨A,p,fun X Y _ _ f => (h X Y f).trans_lt (radius_pos _)⟩
  rintro ⟨A,p,h⟩
  exact ⟨A,p,fun X Y _ _ f => (realMenuMin_zero_iff f _ (Nat.two_pow_pos _)).mpr
    ((realMenuMin_lt_iff f _ (Nat.two_pow_pos _)).mp (h X Y f))⟩

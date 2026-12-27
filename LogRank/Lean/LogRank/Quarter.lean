module

public import LogRank.Round

/-! Protocol recursion with a quarter of the rank surplus removed.
Three steps halve the surplus. -/

@[expose] public section
set_option autoImplicit false

namespace LogRank

variable {R h r d : ℕ}

def shrink (r : ℕ) := (3*r+1) / 4

def QuarterRule (R h : ℕ) : Prop :=
  ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
    (bitMatrix f).rank ≤ R → StripLibrary f (shrink (bitMatrix f).rank) (2^h)

theorem QuarterRule.step (hr : QuarterRule R h)
    (hd : AllBelow (min R (shrink r)) d) : AllBelow (min R r) (h+d) := by
  intro X Y _ _ f hf
  have h1 := hr X Y f (hf.trans (min_le_left _ _))
  have h2 : shrink (bitMatrix f).rank ≤ min R (shrink r) := by unfold shrink; omega
  exact (h1.mono h2 le_rfl).compute le_rfl hd

theorem QuarterRule.messages (hr : QuarterRule R h) (n : ℕ) :
    AllBelow (min R (2^n+1)) (n * (3*h) + 3) := by
  induction n with
  | zero =>
    intro X Y _ _ f hf
    apply (computes_rank_succ f).weaken
    simp only [pow_zero, zero_mul, zero_add] at *
    omega
  | succ n ih =>
    rw [show (n+1)*(3*h) + 3 = h+(h+(h+(n*(3*h)+3))) by ring]
    apply hr.step
    apply hr.step
    apply hr.step
    intro X Y _ _ f hf
    apply ih
    unfold shrink at hf
    rw [pow_succ] at hf
    omega

theorem QuarterRule.compute (hr : QuarterRule R h) :
    AllBelow R (height R * (3*h) + 3) := by
  have hR := lt_two_height R
  simpa only [min_eq_left (show R ≤ 2 ^ height R + 1 by omega)] using hr.messages (height R)

def PolyQuarter : Prop :=
  ∃ A p : ℕ, ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
    let r := (bitMatrix f).rank
    StripLibrary f (shrink r) (2^(A * height r ^ p))

theorem PolyQuarter.claim (hq : PolyQuarter) : Claim := by
  obtain ⟨A,p,h⟩ := hq
  have rule (R : ℕ) : QuarterRule R (A * height R ^ p) := by
    intro X Y _ _ f hf
    exact (h X Y f).mono le_rfl (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left A (Nat.pow_le_pow_left (height_mono hf) _)))
  apply claim_iff_polyCost.mpr
  refine ⟨3*A+3,p+1,fun X Y _ _ f => ?_⟩
  apply ((rule _).compute X Y f le_rfl).weaken
  let a := height (bitMatrix f).rank
  have h1 : 1 ≤ a ^ (p+1) := one_le_pow₀ (height_pos _)
  change a * (3*(A*a^p)) + 3 ≤ (3*A+3) * a ^ (p+1)
  rw [add_mul, show a * (3*(A*a^p)) = 3*A*a^(p+1) by ring]
  exact Nat.add_le_add le_rfl (Nat.le_mul_of_pos_right _ h1)

/-- The free subspaces can be chosen without any row generation
constraint. The approximation norm on the actual vectors is the sup norm. -/
def PolyCubic : Prop :=
  ∃ A p : ℕ, ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
    let r := (bitMatrix f).rank
    freeMenuMin f ((r+1)/2) (2^(A * height r ^ p)) < cubicRadius r

theorem Claim.cubic (h : Claim) : PolyCubic := by
  obtain ⟨A,p,hw⟩ := claim_iff_real_menu.mp h
  refine ⟨A,p,fun X Y _ _ f => ?_⟩
  have hc := (realMenuMin_zero_iff f _ (Nat.two_pow_pos _)).mp (hw X Y f)
  exact ((freeMenuMin_zero_iff f _ (Nat.two_pow_pos _)).mpr hc).trans_lt (cubicRadius_pos _)

theorem PolyCubic.quarter (h : PolyCubic) : PolyQuarter := by
  obtain ⟨A,p,hw⟩ := h
  exact ⟨A,p,fun X Y _ _ f => relaxed_stripLibrary f (Nat.two_pow_pos _) (hw X Y f)⟩

theorem claim_iff_quarter : Claim ↔ PolyQuarter :=
  ⟨fun h => h.cubic.quarter, PolyQuarter.claim⟩

theorem claim_iff_cubic : Claim ↔ PolyCubic :=
  ⟨Claim.cubic, fun h => h.quarter.claim⟩

end LogRank

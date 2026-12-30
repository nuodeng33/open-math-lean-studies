module

public import LogRank.ChoiceReverseLoss

/-! The minimum log loss for half-unit error and the minimum for
exact realization are measured separately. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ChoiceTree

open LogRankConjecture JointAddress JointSelect
open scoped Classical
variable {X Y : Type} {s r b k j : ℕ}

variable [Fintype X] [Fintype Y] {f : X → Y → Bool}

def onset (f : X → Y → Bool) (k : ℕ) : ℕ :=
  sInf {b : ℕ | ¬ Resists f k b}

def exactLoss (f : X → Y → Bool) (k : ℕ) : ℕ :=
  sInf {b : ℕ | ProductRate.Patch f k b}

theorem patch_of_mono (hk : 1 ≤ k) (hm : ¬ Mixed f b) :
    ProductRate.Patch f k b := by
  unfold Mixed at hm
  push Not at hm
  obtain ⟨U,V,hu,hv,t,ht⟩ := hm
  refine ⟨U,V,hu,hv,ProductRate.of_constant (b := !t) hk ?_⟩
  intro x y
  have h := ht x.val x.property y.val y.property
  change f x.val y.val = !t
  cases t <;> cases he : f x.val y.val <;> simp_all

theorem onset_bounds (f : X → Y → Bool) (hk : 1 ≤ k) :
    ¬ Resists f k (onset f k) ∧ ProductRate.Patch f k (exactLoss f k) ∧
    onset f k ≤ exactLoss f k ∧ exactLoss f k ≤ mono f ∧
    mono f ≤ detCommComplexity f + 1 := by
  have hm := patch_of_mono hk (mono_spec f)
  have he : ProductRate.Patch f k (exactLoss f k) :=
    Nat.sInf_mem (s := {b : ℕ | ProductRate.Patch f k b}) ⟨_,hm⟩
  have ha : ¬ Resists f k (exactLoss f k) := fun h => h.no_patch he
  exact ⟨Nat.sInf_mem (s := {b : ℕ | ¬ Resists f k b}) ⟨_,ha⟩, he,
    Nat.sInf_le (s := {b : ℕ | ¬ Resists f k b}) ha,
    Nat.sInf_le (s := {b : ℕ | ProductRate.Patch f k b}) hm, mono_le (short f)⟩

theorem onset_gt (hk : 1 ≤ k) (h : Resists f k b) : b < onset f k :=
  lt_of_not_ge fun he => (onset_bounds f hk).1 (h.mono he)

end LogRank.ChoiceTree

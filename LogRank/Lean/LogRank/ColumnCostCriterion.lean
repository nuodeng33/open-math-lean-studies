module

public import LogRank.ColumnCostRectangle

/-! Variable block ranks and relative signs give equivalent formulations of the original uniform question. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ColumnCost

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BinaryGrowth StatePick
variable {ε : ℝ} [Fintype X] [Fintype Y] [Fintype Z]

variable {f : X → Y → Bool} {a p j u : ℕ}

open Abundant

theorem two_of_short (hf : Computes f m) (hu : m < u) : Two f u := by
  obtain ⟨S,_,T,_,_,_,ha,b,hh⟩ :=
    large_block_of_two_covers (by positivity : 0 < 2^m+2^m)
      (hf.covers false) (hf.covers true) univ univ
  rw [card_univ,card_univ,← Nat.mul_two,← pow_succ] at ha
  exact rectangle (by omega) (ha.trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hu))) hh

def PairedCondition : Prop :=
  ∃ A p : ℕ, 8 ≤ A ∧ 0 < p ∧
    ∀ (r : ℕ) (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
    (commMatrix f).rank ≤ r →
    Two f (A*height r^p) ∨ Two (Function.swap f) (A*height r^p)

def Criterion : Prop :=
  ∃ A p : ℕ, 8 ≤ A ∧ 0 < p ∧
    ∀ (r : ℕ) (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
    (commMatrix f).rank ≤ r →
    Affordable f (A*height r^p) ∨ Affordable (Function.swap f) (A*height r^p)

theorem paired_of_claim (h : Claim) : PairedCondition := by
  obtain ⟨A,p,hp⟩ := claim_iff_polyCost.mp h
  refine ⟨A+8,p+1,by omega,by omega,fun r X Y _ _ f hr => Or.inl ?_⟩
  apply two_of_short (hp _ _ f)
  apply lt_of_le_of_lt (Nat.mul_le_mul_left A
    ((Nat.pow_le_pow_left (height_mono hr) p).trans
      (Nat.pow_le_pow_right (height_pos r) (Nat.le_succ _))))
  exact Nat.mul_lt_mul_of_pos_right (by omega) (by have := height_pos r; positivity)

theorem of_paired (h : PairedCondition) : Criterion := by
  obtain ⟨A,p,ha,hp,he⟩ := h
  exact ⟨A,p,ha,hp,fun r X Y _ _ f hr => (he r X Y f hr).imp Two.affordable Two.affordable⟩

theorem claim_of_criterion (h : Criterion) : Claim := by
  obtain ⟨A,p,ha,hp,he⟩ := h
  apply claim_iff_polyCost.mpr
  refine ⟨8192*A^4,p*4,fun X Y _ _ f => ?_⟩
  let r := (commMatrix f).rank
  let u := A*height r^p
  have hu : 8 ≤ u := ha.trans (Nat.le_mul_of_pos_right _ (by have := height_pos r; positivity))
  have hr : height r ≤ u := by
    apply le_trans _ (Nat.le_mul_of_pos_left _ (by omega : 0 < A))
    simpa only [pow_one] using Nat.pow_le_pow_right (height_pos r) hp
  have hh := run (f := f) (r := r) le_rfl hu hr
    (fun l e => he r _ _ _ (rank_pullInputs f l e))
  apply (computes_iff _).mpr
  unfold u r at hh
  rw [mul_pow,← pow_mul,← Nat.mul_assoc] at hh
  exact hh

theorem claim_iff : Claim ↔ Criterion :=
  ⟨fun h => of_paired (paired_of_claim h),claim_of_criterion⟩

theorem claim_iff_paired : Claim ↔ PairedCondition :=
  ⟨paired_of_claim,fun h => claim_of_criterion (of_paired h)⟩

end LogRank.ColumnCost

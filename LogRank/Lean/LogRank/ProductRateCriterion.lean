module

public import LogRank.ProductRateLocal

/-! Equivalence with the original uniform conjecture. Uniform existence of the two Gram factors on a large rectangle is the remaining requirement. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ProductRate

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Real JointPick PairLaw PairEstimate
variable {a b c e p θ δ t μ : ℝ}

set_option exponentiation.threshold 2000

open PairBand PairCut PairBlock
variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype I]
  {f : X → Y → Bool} {w : Bool}
  {z u E : Matrix Y Z ℝ} {v l D : Matrix X I ℝ}

def Criterion : Prop :=
  ∃ A p : ℕ, 64 ≤ A ∧ 0 < p ∧
    ∀ (r : ℕ) (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
    (commMatrix f).rank ≤ r →
    Patch f (A*height r^p) (A*height r^p)

theorem of_claim (h : Claim) : Criterion := by
  obtain ⟨A,p,hp⟩ := claim_iff_polyCost.mp h
  refine ⟨A+64,p+1,by omega,by omega,fun r X Y _ _ f hr => ?_⟩
  apply of_short (hp _ _ f)
  apply lt_of_le_of_lt (Nat.mul_le_mul_left A
    ((Nat.pow_le_pow_left (height_mono hr) p).trans
      (Nat.pow_le_pow_right (height_pos r) (Nat.le_succ _))))
  exact Nat.mul_lt_mul_of_pos_right (by omega) (by have := height_pos r; positivity)

theorem claim_of (h : Criterion) : Claim := by
  obtain ⟨A,p,ha,hp,he⟩ := h
  apply claim_iff_polyCost.mpr
  refine ⟨22*A^1411,p*1411,fun X Y _ _ f => ?_⟩
  let r := (commMatrix f).rank
  let u := A*height r^p
  have hu : 64 ≤ u := ha.trans (Nat.le_mul_of_pos_right _ (by have := height_pos r; positivity))
  have hr : height r ≤ u := by
    apply le_trans _ (Nat.le_mul_of_pos_left _ (by omega : 0 < A))
    simpa only [pow_one] using Nat.pow_le_pow_right (height_pos r) hp
  have hh := estimated (f := f) (r := r) hu le_rfl hr
    (fun l e => he r _ _ _ (rank_pullInputs f l e))
  unfold u r at hh
  rw [mul_pow,← pow_mul,← Nat.mul_assoc] at hh
  exact hh

theorem claim_iff : Claim ↔ Criterion := ⟨of_claim,claim_of⟩

end LogRank.ProductRate

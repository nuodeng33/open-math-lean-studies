module

public import LogRank.RectangleWitness

/-! A sparse local polynomial witness criterion for the original
communication conjecture. Both degrees below are allowed to vary:
the exponent of the budget is universal, the individual witness
degree may depend on the entire cell. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}


def ListsCriterion :=
  ∃ A p : ℕ, 32 ≤ A ∧ 0 < p ∧
    ∀ (r : ℕ) (f : Fin (2^screen (A*height r^p)) → Fin (2^screen (A*height r^p)) → Bool),
    (bitMatrix f).rank ≤ r →
    Rich (A*height r^p) f ∨ Rich (A*height r^p) (Function.swap f)

theorem criterion_of_claim (h : Claim) : ListsCriterion := by
  obtain ⟨A,p,hp⟩ := claim_iff_polyCost.mp h
  refine ⟨A+32,p+1,by omega,by omega,fun r f hr => Or.inl ?_⟩
  apply rich_of_short (hp _ _ f)
  apply lt_of_le_of_lt (Nat.mul_le_mul_left A
    ((Nat.pow_le_pow_left (height_mono hr) p).trans
      (Nat.pow_le_pow_right (height_pos r) (Nat.le_succ _))))
  exact Nat.mul_lt_mul_of_pos_right (by omega) (by have := height_pos r; positivity)

theorem claim_of_criterion (h : ListsCriterion) : Claim := by
  obtain ⟨A,p,ha,hp,he⟩ := h
  apply claim_iff_polyCost.mpr
  refine ⟨2^21*A^7,p*7,fun X Y _ _ f => ?_⟩
  let r := (bitMatrix f).rank
  let u := A*height r^p
  have hu : 32 ≤ u := ha.trans (Nat.le_mul_of_pos_right _ (by have := height_pos r; positivity))
  have hr : height r ≤ u := by
    apply le_trans _ (Nat.le_mul_of_pos_left _ (by omega : 0 < A))
    simpa only [pow_one] using Nat.pow_le_pow_right (height_pos r) hp
  have h0 : RichLists u f :=
    fun l v => he r _ (rank_pullInputs f l v)
  have hh := rich_lists_protocol hu hr h0
  unfold u r at hh
  rwa [mul_pow,← pow_mul,← Nat.mul_assoc] at hh

theorem claim_iff_masks : Claim ↔ ListsCriterion :=
  ⟨criterion_of_claim,claim_of_criterion⟩

theorem no_claim (h : ¬Claim) {A p : ℕ} (ha : 32 ≤ A) (hp : 0 < p) :
    ∃ (r : ℕ) (f : Fin (2^screen (A*height r^p)) → Fin (2^screen (A*height r^p)) → Bool),
    (bitMatrix f).rank ≤ r ∧
    ¬Rich (A*height r^p) f ∧ ¬Rich (A*height r^p) (Function.swap f) := by
  by_contra! he
  exact h (claim_of_criterion ⟨A,p,ha,hp,fun r f hr => or_iff_not_imp_left.mpr
    (he r f hr)⟩)

end LogRank.Angle

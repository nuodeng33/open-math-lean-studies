module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import LogRank.SpreadAtom

/-! Each sum of labels admits a short lift, even relative to an arbitrary
offset. Choosing a sign does not change the label in a binary quotient. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.Tile
open Finset
open scoped Classical

variable {E G X : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [AddCommGroup G] {L : Submodule ℤ E} {R : ℝ}

private theorem signed_step (π : L →+ G) (hG : ∀ u : G, u + u = 0)
    (w : E) (v : L) :
    ∃ u : L, π u = π v ∧ ‖w + (u : E)‖^2 ≤ ‖w‖^2 + ‖(v : E)‖^2 := by
  by_cases h : ‖w + (v : E)‖^2 ≤ ‖w‖^2 + ‖(v : E)‖^2
  · exact ⟨v,rfl,h⟩
  refine ⟨-v,(map_neg π v).trans (neg_eq_of_add_eq_zero_left (hG _)),?_⟩
  rw [Submodule.coe_neg,← sub_eq_add_neg]
  linarith only [h,parallelogram_law_with_norm ℝ w (v : E)]

private theorem signed_sum {I : Type} (π : L →+ G) (hG : ∀ u : G, u + u = 0)
    (v : I → L) (hv : ∀ i, ‖(v i : E)‖ ≤ R) (w : E) (S : Finset I) :
    ∃ u : L, π u = ∑ i ∈ S, π (v i) ∧
      ‖w + (u : E)‖^2 ≤ ‖w‖^2 + (S.card : ℝ)*R^2 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨u,hu,hs⟩ := ih
    obtain ⟨a,ha,he⟩ := signed_step π hG (w + (u : E)) (v i)
    refine ⟨u+a,by rw [map_add,hu,ha,sum_insert hi,add_comm],?_⟩
    rw [Submodule.coe_add,← add_assoc,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    linarith only [hs,he,pow_le_pow_left₀ (norm_nonneg _) (hv i) 2]

variable [Fintype G] [Fintype X]

theorem digit_lift (π : L →+ G) (hG : ∀ u : G, u + u = 0)
    (p : Spread.Law X) (x : X → L) (hx : ∀ i, ‖(x i : E)‖ ≤ R)
    {n : ℕ} (z : Fin n → G)
    (hz : (∏ i, (Spread.law p (fun i => π (x i))).val (z i)) ≠ 0) (w : E) :
    ∃ u : L, π u = ∑ i, z i ∧
      ‖w + (u : E)‖^2 ≤ ‖w‖^2 + (n : ℝ)*R^2 := by
  let f := fun i => π (x i)
  have hp (i : Fin n) : 0 < (Spread.law p f).val (z i) :=
    lt_of_le_of_ne (Spread.nn _ _) (Ne.symm (prod_ne_zero_iff.mp hz i (mem_univ i)))
  choose y _ hy using fun i => Spread.law_witness (f := f) (p := p) (hp i)
  obtain ⟨u,hu,he⟩ := signed_sum π hG (fun i => x (y i)) (fun i => hx (y i)) w univ
  rw [card_univ,Fintype.card_fin] at he
  exact ⟨u,hu.trans (sum_congr rfl fun i _ => hy i),he⟩

end LogRank.Tile

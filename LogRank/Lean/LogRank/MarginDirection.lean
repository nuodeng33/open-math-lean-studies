module

public import LogRank.MarginPiece

/-!
Either Alice or Bob has one extraction rule valid for all sets
on that side. The selected sets are tested against all remaining
inputs of the other person.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SignTest

open Finset LogRank.Positive
variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {r B a d : ℕ}

def OnSide (f : X → Y → Bool) (r d : ℕ) (A : Finset X) : Prop :=
  ∃ U ⊆ A, A.card ≤ 2^d*U.card ∧ Thin f ((r+1)/2) U

omit [Fintype X] [Fintype Y] in
theorem empty_side (f : X → Y → Bool) (r d : ℕ) {A : Finset X} (ha : ¬ A.Nonempty) :
    OnSide f r d A := by
  rw [not_nonempty_iff_eq_empty.mp ha]
  exact ⟨∅,le_rfl,by simp,le_trans (Matrix.rank_le_card_height _) (by simp)⟩

theorem split_sides (hr : 4 ≤ r) (hf : (bitMatrix f).rank ≤ r)
    (A : Finset X) (D : Finset Y) (ha : A.Nonempty) (hd : D.Nonempty)
    (h : Patch (block f A D) r d) :
    OnSide f r (d+4) A ∨ OnSide (Function.swap f) r (d+4) D := by
  obtain ⟨S,hS,T,hT,c,hst,he⟩ := inside h
  have hl := rank_target S T c
  have hx := side (card_pos.mpr hd) hst (card_le_card hT)
  have hy := side (card_pos.mpr ha)
    (show D.card*A.card ≤ 2^d*(T.card*S.card) by
      rwa [Nat.mul_comm D.card,Nat.mul_comm T.card]) (card_le_card hS)
  rcases Greedy.strip_of_edits (f := f) (b := 1) S T (target S T c)
    (by omega) hf (by omega) (by rw [Nat.one_mul]; exact he) with hs|ht
  · obtain ⟨U,hu,hs,hh⟩ := hs
    left
    refine ⟨U,hu.trans hS,?_,hh.mono (by omega)⟩
    rw [pow_add,mul_assoc]
    exact hx.trans (Nat.mul_le_mul_left _ (hs.trans (Nat.mul_le_mul_right _ (by decide))))
  obtain ⟨V,hv,ht,hh⟩ := ht
  right
  refine ⟨V,hv.trans hT,?_,hh.mono (by omega)⟩
  rw [pow_add,mul_assoc]
  exact hy.trans (Nat.mul_le_mul_left _ ht)

def charge (a B r : ℕ) := a+exponent B r+4

theorem direction (hr : 4 ≤ r) (hf : (bitMatrix f).rank ≤ r) (hb : 0 < B)
    (h : ∀ (A : Finset X) (D : Finset Y), A.Nonempty → D.Nonempty →
      Piece (block f A D) B a) : Direction f ((r+1)/2) (2^charge a B r) := by
  apply or_iff_not_imp_left.mpr
  intro hn
  obtain ⟨A,hA⟩ := not_forall.mp hn
  have ha : A.Nonempty := by
    by_contra he
    exact hA (empty_side _ _ _ he)
  intro D
  by_cases hd : D.Nonempty
  · exact (split_sides hr hf A D ha hd ((h A D ha hd).extract hb r)).resolve_left hA
  exact empty_side _ _ _ hd

theorem Separates.direction (h : Separates f B) (hr : 4 ≤ r)
    (hf : (bitMatrix f).rank ≤ r) (hb : 0 < B) :
    Direction f ((r+1)/2) (2^charge 0 B r) :=
  SignTest.direction hr hf hb (fun _ _ _ _ => (h.pull _ _).whole)

end LogRank.SignTest

module

public import RankCompetition.NR01.TransferActivePair

/-! A consequence combining rank balance with the local quadratic
obstruction inside a proper coordinate face. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Module
open scoped Classical

namespace RankCompetition.NR01.Transfer

open RankCompetition.NR01.Odd Odd.Slice SpanCuts

variable {n r : ℕ} [NeZero n] {p : Pair n r}
  {e : Fin n → LiftVertices p} {W : Finset (Fin n)}

def affected (p : Pair n r) (L : Finset (Fin r)) (x : LiftVertices p) :=
  LargeAt p L x ∨ ∃ y, Linked x y ∧ Stays L y ∧ 0 < deficit p y

def ObstructedFace (p : Pair n r) (e : Fin n → LiftVertices p) (W : Finset (Fin n)) :=
  DenseSubset (fun j => (e j).val) W ∧
    (supportUnion p e W).card < r ∧
    ∀ x, Stays (supportUnion p e W) x → deficit p x = 0 → affected p (supportUnion p e W) x

theorem SimpleLift.face_obstruction (hs : SimpleLift p) (hn : 3 ≤ n)
    (hr : r < prediction n) (h : Visible p e)
    (he : 2 * finrank ℝ p.space = r + 2) :
    ∃ W, ObstructedFace p e W ∧ 5 ≤ W.card ∧
      W.card = 2^(dim (fun j => (e j).val) W - 1) + 1 := by
  obtain ⟨W,hw,h₀,h₅,_,_,_⟩ := balanced_even hn hr he h
  have hne : W.card ≠ 4 := by omega
  have hu : (supportUnion p e W).card < 2 * (r+1-finrank ℝ p.space) :=
    (living_le e hw).2 hne
  refine ⟨W,⟨hw,by omega,?_⟩,h₅,h₀⟩
  exact fun _ hc hx => hs.face_alternative hn h hw hne hx hc

lemma SimpleLift.face_odd (hs : SimpleLift p) (hn : 3 ≤ n)
    (hr : r < prediction n) (h : Visible p e)
    (he : 2 * finrank ℝ p.space = r + 3) :
    (∃ W, DenseSubset (fun j => (e j).val) W ∧ W.card = 4 ∧
      (supportUnion p e W).card < r) ∨
    ∃ W, ObstructedFace p e W ∧ 7 ≤ W.card ∧ (supportUnion p e W).card + 2 ≤ r := by
  obtain ⟨W,hw,he',_,_,_⟩ := balanced_odd hn hr he h
  by_cases hne : W.card = 4
  · have hu : (supportUnion p e W).card ≤ 2 * (r+1-finrank ℝ p.space) :=
      (living_le e hw).1
    have := hw.labels_count
    have := hw.three
    have := card_le_univ (labels (fun j => (e j).val) W)
    rw [Fintype.card_fin] at this
    exact Or.inl ⟨W,hw,hne,by omega⟩
  have hu : (supportUnion p e W).card < 2 * (r+1-finrank ℝ p.space) :=
    (living_le e hw).2 hne
  have h₇ : 7 ≤ W.card := by
    have ht := hw.three
    have h₄ : 4 ≤ dim (fun j => (e j).val) W := by
      by_contra! h₃
      rw [show dim (fun j => (e j).val) W = 3 by omega] at he'
      omega
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 1 ≤ dim (fun j => (e j).val) W - 3 by omega)
    omega
  right
  refine ⟨W,⟨hw,by omega,?_⟩,h₇,by omega⟩
  exact fun _ hc hx => hs.face_alternative hn h hw hne hx hc

end RankCompetition.NR01.Transfer

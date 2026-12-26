module

public import RankCompetition.NR01.TransferCubeBound

/-! An exact lower bound from the simultaneous row rank of
two nonnegative families with disjoint diagonal supports. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Module
open scoped Classical

namespace RankCompetition.NR01.Transfer
open SpanCuts SpanCuts.Cube

variable {n r : ℕ}

def joined (F G : Fin n → Fin r → ℝ) (x : Fin n) : Fin r ⊕ Fin r → ℝ :=
  Sum.elim (F x) (G x)

def together (F G : Fin n → Fin r → ℝ) := dim (joined F G) univ

structure Hollow (F G : Fin n → Fin r → ℝ) : Prop where
  left : ∀ x i, 0 ≤ F x i
  right : ∀ x i, 0 ≤ G x i
  diag : ∀ x i, F x i = 0 ∨ G x i = 0
  cross : ∀ x y, x ≠ y → ∃ i, F x i ≠ 0 ∧ G y i ≠ 0

variable {F G : Fin n → Fin r → ℝ}

lemma Hollow.directed (h : Hollow F G) :
    Directed (joined F G) univ Sum.inl Sum.inr := by
  intro x hx y hy hne
  obtain ⟨i,hi,hj⟩ := h.cross _ _ hne
  refine ⟨i,⟨⟨x,hx,hi⟩,⟨y,hy,hj⟩,fun z _ => h.diag z i⟩,
    mem_hit.mpr ⟨hx,hi⟩,mem_hit.mpr ⟨hy,hj⟩⟩

lemma Hollow.nonzero (h : Hollow F G) (hn : 2 ≤ n) (x : Fin n) : joined F G x ≠ 0 := by
  let _ : Nontrivial (Fin n) := ⟨⟨⟨0,by omega⟩,⟨1,by omega⟩,by simp⟩⟩
  obtain ⟨y,hy⟩ := exists_ne x
  obtain ⟨k,hk,_⟩ := h.cross _ _ hy.symm
  exact fun he => hk (congrFun he (Sum.inl k))

lemma Hollow.nn (h : Hollow F G) (x : Fin n) (i) : 0 ≤ joined F G x i := by
  cases i with
  | inl k => exact h.left _ _
  | inr k => exact h.right _ _

theorem Hollow.lower (h : Hollow F G) (hn : 3 ≤ n)
    (hs : 2 * together F G ≤ r + 3) : prediction n ≤ r := by
  have hb := h.directed.bound (fun x _ => h.nonzero (by omega) x)
    (fun x _ => h.nn x) (by rw [Fintype.card_fin];exact hs)
  rw [card_univ,Fintype.card_fin,Fintype.card_fin] at hb
  exact prediction_of_capacity hn hb

theorem Hollow.either (h : Hollow F G) (hn : 3 ≤ n) :
    8 * n ≤ 3 * 2 ^ together F G ∨ n ^ 2 ≤ 2 ^ r := by
  by_cases hs : 8 * n ≤ 3 * 2 ^ together F G
  · exact Or.inl hs
  have hd : Large (joined F G) univ :=
    ⟨fun x _ => h.nn x,fun x _ => h.nonzero (by omega) x,h.directed.split,
      by rw [card_univ,Fintype.card_fin];exact lt_of_not_ge hs⟩
  exact Or.inr (by simpa only [card_univ,Fintype.card_fin] using hd.squared h.directed)

end RankCompetition.NR01.Transfer

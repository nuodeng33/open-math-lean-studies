module

public import LogRank.FrontierFlat

/-! Localize a reported defect to one unordered subset of an ordered sample. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Frontier

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Sample
variable {a j s u v N L D : ℕ}


def rowRank (M : Matrix X Y ℝ) (x : Fin m → X) (A : Finset (Fin m)) :=
  (M.submatrix (fun i : A => x i.val) id).rank

theorem select [Fintype X] [Nonempty X] [Finite Y] (M : Matrix X Y ℝ)
    (S : Finset (Fin m → X)) {C : ℕ} (hs : Fintype.card X^m ≤ C*S.card)
    (h : ∀ x ∈ S, ∃ A : Finset (Fin m), A.card = a ∧ rowRank M x A ≤ j) :
    ∃ T : Finset (Fin a → X), Fintype.card X^a ≤ C*m.choose a*T.card ∧
      ∀ x ∈ T, (M.submatrix x id).rank ≤ j := by
  let Q := (univ : Finset (Fin m)).powersetCard a
  have hS : S.Nonempty := card_pos.mp
    (Nat.pos_of_mul_pos_left ((Nat.pow_pos Fintype.card_pos).trans_le hs))
  obtain ⟨A,B,_,hc,hb⟩ := fix_code S hS (fun A : Q => fun x => rowRank M x A.val ≤ j)
    (by
      intro x hx
      obtain ⟨A,ha,hh⟩ := h x hx
      exact ⟨⟨A,mem_powersetCard.mpr ⟨subset_univ _,ha⟩⟩,hh⟩)
  have he : A.val.card = a := (mem_powersetCard.mp A.property).2
  rw [Fintype.card_coe,show Q = (univ : Finset (Fin m)).powersetCard a from rfl,card_powersetCard,card_univ,Fintype.card_fin] at hc
  let p := (Fintype.equivFinOfCardEq (show Fintype.card ↥A.val = a by simpa using he)).symm
  let e := p.toEmbedding.trans (Function.Embedding.subtype _)
  have hh := hs.trans (Nat.mul_le_mul_left _ hc)
  rw [← mul_assoc] at hh
  obtain ⟨_,T,ht,hx⟩ := leave e B hh
  refine ⟨T,ht,fun x hx' => ?_⟩
  obtain ⟨w,hw,rfl,_⟩ := hx x hx'
  exact (rank_submatrix_le (M.submatrix (fun i : A.val => w i.val) id) p id).trans (hb _ hw)

end LogRank.Frontier

module

public import LocalFlags.Lift

@[expose] public section
namespace MultiplicationBudget.LocalFlags
open CutRanks Variations Specialization ProjectiveSections Submodule Polynomial
noncomputable section

open Finset IsLocalRing

def Paired {K : Type} [Field K] [CharZero K] {D : Finset ℕ}
    (O : ValuationSubring K) (S : Directions K) (x y : D → K) (i j : D) :=
  ∃ B, Above O S B ∧ Leading B x i ∧ Leading B y j

def Offers (D : Finset ℕ) (m p q : ℕ) (ok : D → D → Prop) :=
  ∃ F ⊆ upto D m, (upto D m).card ≤ F.card+p ∧
    ∀ i ∈ F, ∃ G ⊆ upto D m, (upto D m).card ≤ G.card+q ∧ ∀ j ∈ G, ok i j

lemma Offers.mono {D : Finset ℕ} {m p q : ℕ} {ok good : D → D → Prop}
    (h : Offers D m p q ok) (le : ∀ i j, ok i j → good i j) : Offers D m p q good := by
  obtain ⟨F,sub,sz,hf⟩ := h
  refine ⟨F,sub,sz,?_⟩
  intro i hi
  obtain ⟨G,below,large,hg⟩ := hf i hi
  exact ⟨G,below,large,fun j hj => le _ _ (hg _ hj)⟩

variable {K : Type} [Field K] [CharZero K] {D : Finset ℕ}
  {f g : K[X]} {w : D → ℕ → K} {S : Directions K} {a b : D} {z : ℕ}

theorem Data.pairs (h : Data S w a b z f g) (ba : b.val ≤ a.val) :
    Offers D (threshold a.val b.val z) (slack S D f a) (unused S D f g a b z)
      (Paired ⊤ S (coordinates D f) (coordinates D g)) := by
  refine ⟨_,inter_subset_right,h.first_low ba ⊤,?_⟩
  intro i hi
  obtain ⟨B,e,first⟩ := choices_iff.mp (mem_inter.mp hi).1
  obtain ⟨T,le,room⟩ := h.second_low B
  refine ⟨_,inter_subset_right,room,?_⟩
  intro j hj
  obtain ⟨E,u,second⟩ := choices_iff.mp (mem_inter.mp hj).1
  have ext : Above B T E := u
  exact ⟨E,transitive e ext (le.trans inf_le_left),ext.leading (still_on_rows le) first,second⟩

variable {O B : ValuationSubring K} {x y : D → K} {i j : D}

lemma paired_up [CharZero (ResidueField B)] (e : Above O S B)
    (a₀ : Leading B x a) (b₀ : Leading B y b)
    (h : Paired ⊤ (relative e) (reduction a₀) (reduction b₀) i j) :
    Paired O S x y i j := by
  obtain ⟨E,u,p,q⟩ := h
  exact ⟨compose B E,above_compose e u,lifted a₀ p,lifted b₀ q⟩

end
end MultiplicationBudget.LocalFlags

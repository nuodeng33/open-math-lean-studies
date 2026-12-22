module

public import Variations.SelectRows

@[expose] public section
namespace MultiplicationBudget.Variations
open Polynomial CutRanks
noncomputable section

open Module Submodule ReverseBounds

variable {K : Type} [Field K] [CharZero K] {A B J : Finset ℕ}
  {n k M L R N b r : ℕ} {P : Route K} {X W : Space K}

lemma Before.small_half (h : Before A B) (loss : J.card ≤ 4*N) :
    (J ∩ A).card ≤ 2*N ∨ (J ∩ B).card ≤ 2*N := by
  have dis : Disjoint (J ∩ A) (J ∩ B) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (lt_irrefl i) (h i (Finset.mem_inter.mp hi).2 i (Finset.mem_inter.mp hj).2)
  have sub : J ∩ A ∪ J ∩ B ⊆ J := Finset.union_subset Finset.inter_subset_left
    Finset.inter_subset_left
  have le := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis] at le
  omega

namespace Route

def joinBatches (P : Route K) (X : Space K) (A B : Finset ℕ) :=
  X ⊔ collect P.product (A ∪ B)

lemma choose_pair (h : P.Valid b n) (block : P.Batch n N M L r A)
    (block' : P.Batch n N L R r B) (order : Before A B) (le : M ≤ L)
    (hx : X ≤ low K M) (old : ∀ i ∈ A ∪ B, X ≤ P.V i) (cut : ∀ i ∈ A ∪ B, i < k)
    (hw : W ≤ P.joinBatches X A B)
    (loss : finrank K ↥(P.joinBatches X A B) ≤ finrank K W + 4*N) :
    ∃ D y x Γ, P.Selected X W n k N y r D x Γ := by
  have fx := ((low_bound K M).mono hx).finite
  have fc := (collect_bound P.product (A ∪ B)).finite
  have fj : FiniteDimensional K (P.joinBatches X A B) := by unfold joinBatches;infer_instance
  have fw := Submodule.finiteDimensional_of_le hw
  obtain ⟨J,e⟩ := echelon (W ⊔ X) P.product (A ∪ B) inferInstance
  have small : J.card ≤ 4*N := by
    have le : W ⊔ X ⊔ collect P.product (A ∪ B) ≤ P.joinBatches X A B :=
      sup_le (sup_le hw le_sup_left) le_sup_right
    have h₁ := Submodule.finrank_mono le
    have h₂ := Submodule.finrank_mono (show W ≤ W ⊔ X from le_sup_left)
    have h₃ := e.count
    omega
  rcases order.small_half small with small|small
  · have sub : A ⊆ A ∪ B := Finset.subset_union_left
    have earlier (i : ℕ) (hi : i ∈ A) (j : ℕ) (hj : j ∈ A ∪ B) (lt : j < i) (out : j ∉ A) :
        (P.product j).natDegree ≤ M :=
      False.elim (lt.not_ge (order i hi j ((Finset.mem_union.mp hj).resolve_left out)).le)
    obtain ⟨x,Γ,sel⟩ := select_rows h block sub hx (fun i hi => old i (sub hi))
      (fun i hi => cut i (sub hi)) earlier e small
    exact ⟨_,_,x,Γ,sel⟩
  have sub : B ⊆ A ∪ B := Finset.subset_union_right
  have earlier (_ : ℕ) (_ : True) (j : ℕ) (hj : j ∈ A ∪ B) (out : j ∉ B) :
      (P.product j).natDegree ≤ L := block.cap _ ((Finset.mem_union.mp hj).resolve_right out)
  obtain ⟨x,Γ,sel⟩ := select_rows h block' sub (hx.trans (low_mono le))
    (fun i hi => old i (sub hi)) (fun i hi => cut i (sub hi))
    (fun i _ j hj _ out => earlier i trivial j hj out) e small
  exact ⟨_,_,x,Γ,sel⟩

end Route

end
end MultiplicationBudget.Variations

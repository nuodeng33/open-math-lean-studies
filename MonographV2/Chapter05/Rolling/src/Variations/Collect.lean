module

public import Variations.Blocks

@[expose] public section
namespace MultiplicationBudget.Variations
open Polynomial CutRanks
noncomputable section

open Module Submodule

variable {K : Type} [Field K] {A B : Finset ℕ} {x y : ℕ → K[X]} {S T : Space K}
  {n i : ℕ}

def collect (x : ℕ → K[X]) (A : Finset ℕ) : Space K :=
  span K (x '' (A : Set ℕ))

def prior (A : Finset ℕ) (i : ℕ) := A.filter (fun j => j < i)

lemma at_mem (x : ℕ → K[X]) (hi : i ∈ A) : x i ∈ collect x A :=
  subset_span (Set.mem_image_of_mem _ hi)

lemma collected (h : ∀ i ∈ A, x i ∈ S) : collect x A ≤ S := by
  apply span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  exact h i hi

lemma collect_subset (x : ℕ → K[X]) (h : A ⊆ B) : collect x A ≤ collect x B :=
  collected fun _ hi => at_mem x (h hi)

lemma prior_subset (h : A ⊆ B) (i : ℕ) : prior A i ⊆ prior B i := Finset.filter_subset_filter _ h

lemma prior_all (h : ∀ j ∈ A, j < i) : prior A i = A := Finset.filter_true_of_mem h

lemma collect_bound (x : ℕ → K[X]) (A : Finset ℕ) : Bound (collect x A) A.card := by
  let f := fun i : A => x i.val
  have eq : x '' (A:Set ℕ) = Set.range f := by
    ext y
    exact ⟨by rintro ⟨i,hi,rfl⟩;exact ⟨⟨i,hi⟩,rfl⟩,
      by rintro ⟨i,rfl⟩;exact ⟨i,i.property,rfl⟩⟩
  rw [collect,eq]
  simpa only [Fintype.card_coe] using columns f

lemma collect_insert (x : ℕ → K[X]) (A : Finset ℕ) (i : ℕ) :
    collect x (insert i A) = collect x A ⊔ span K {x i} := by
  rw [collect,Finset.coe_insert,Set.image_insert_eq,span_insert,sup_comm]
  rfl

lemma collect_union (x : ℕ → K[X]) (A B : Finset ℕ) :
    collect x (A ∪ B) = collect x A ⊔ collect x B := by
  rw [collect,Finset.coe_union,Set.image_union,span_union]
  rfl

lemma collect_empty (x : ℕ → K[X]) : collect x ∅ = ⊥ := by simp [collect]

lemma collect_relation (h : ∀ j ∈ A, x j-y j ∈ T) :
    collect x A ≤ collect y A ⊔ T := by
  apply collected
  intro i hi
  exact mem_sup.mpr ⟨_,at_mem y hi,_,h i hi,by abel⟩

end
end MultiplicationBudget.Variations

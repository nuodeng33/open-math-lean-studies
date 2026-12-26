module

public import StructureCompetition.SemiGeometry.Moving

/-! Finite covers by sets satisfying a given property, with an induction principle. -/
@[expose] public section
namespace StructureCompetition.SemiGeometry
open RealProjection Set Filter Topology
open scoped Polynomial Classical
noncomputable section

variable {X Y : Type*} {P Q : Set X → Prop} {S T : Set X}

inductive Covered (P : Set X → Prop) : Set X → Prop where
  | empty : Covered P ∅
  | single {U} : P U → Covered P U
  | union {U V} : Covered P U → Covered P V → Covered P (U ∪ V)

namespace Covered

theorem refine (h : Covered P S) (g : ∀ U, U ⊆ S → P U → Covered Q U) : Covered Q S := by
  induction h with
  | empty => exact .empty
  | single hp => exact g _ Subset.rfl hp
  | union _ _ i j =>
    exact .union (i fun U hu => g U (hu.trans subset_union_left))
      (j fun U hu => g U (hu.trans subset_union_right))

theorem map {R : Set Y → Prop} (h : Covered P S) (f : Set X → Set Y) (he : f ∅ = ∅)
    (hu : ∀ A B, f (A ∪ B) = f A ∪ f B)
    (g : ∀ U, P U → Covered R (f U)) : Covered R (f S) := by
  induction h with
  | empty => rw [he]; exact .empty
  | single hp => exact g _ hp
  | union _ _ i j => rw [hu]; exact .union i j

theorem finite (h : Covered P S) :
    ∃ C : Set (Set X), C.Finite ∧ ⋃₀ C = S ∧ ∀ U ∈ C, P U := by
  induction h with
  | empty => exact ⟨∅,finite_empty,sUnion_empty,by simp⟩
  | @single U hp => exact ⟨{U},finite_singleton _,sUnion_singleton _,by simpa⟩
  | union _ _ i j =>
    obtain ⟨A,hA,rfl,ha⟩ := i
    obtain ⟨B,hB,rfl,hb⟩ := j
    exact ⟨A ∪ B,hA.union hB,sUnion_union _ _,fun U hu => hu.elim (ha U) (hb U)⟩

theorem of_finite {ι : Type*} {A : Set ι} (ha : A.Finite) (f : ι → Set X)
    (h : ∀ i ∈ A, P (f i)) : Covered P (⋃ i ∈ A, f i) := by
  induction A, ha using Set.Finite.induction_on with
  | empty => simp only [biUnion_empty]; exact .empty
  | @insert i A hi _ ih =>
    rw [biUnion_insert]
    exact .union (.single (h _ (mem_insert _ _))) (ih fun j hj => h j (mem_insert_of_mem _ hj))

theorem of_labels {ι : Type*} [Finite ι] (f : X → ι)
    (h : ∀ x ∈ S, P {y | f x = f y}) (hm : ∀ x ∈ S, ∀ y, f x = f y → y ∈ S) :
    Covered P S := by
  have hc := of_finite (P := P) (Set.toFinite (f '' S)) (fun a => {y | a = f y})
    (by rintro _ ⟨x,hx,rfl⟩; exact h x hx)
  convert hc using 1
  ext y
  simp only [mem_iUnion,exists_prop,mem_ofPred_eq]
  exact ⟨fun hy => ⟨_,⟨_,hy,rfl⟩,rfl⟩,by rintro ⟨_,⟨x,hx,rfl⟩,he⟩; exact hm _ hx _ he⟩

end Covered

end

end StructureCompetition.SemiGeometry

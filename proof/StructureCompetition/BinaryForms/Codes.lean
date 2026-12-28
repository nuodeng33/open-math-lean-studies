module

public import StructureCompetition.BinaryForms.AxisLabels

/-! Enumerate the admissible contact counts and sign types, without identifying repeated numerical values. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d k : ℕ} {z : Bool}

def labels (d : ℕ) : Finset (ℕ × Bool) :=
  if Even d then
    (Finset.range (d/2+1)).image (fun i => (i,true)) ∪
      (Finset.range (d/2)).image (fun i => (2*(i+1),false))
  else
    insert (2,false) ((Finset.range (d/2+1)).image (fun i => (2*i+1,false)))

def Labelled (d k : ℕ) (z : Bool) :=
  (k=0 ∧ Even d ∧ z=true) ∨ (k=1 ∧ (Even d ↔ z=true)) ∨
    (k=2 ∧ (z=true → Even d)) ∨ Admissible d k (orientation z)

theorem labels_mem (hd : 3≤d) : (k,z)∈labels d ↔ Labelled d k z := by
  unfold labels Labelled Admissible
  split
  · rename_i he
    cases z
    · norm_num [orientation,Finset.mem_image,he]
      rw [Nat.even_iff] at he
      simp only [Nat.even_iff]
      constructor
      · rintro ⟨i,hi,eq⟩
        omega
      intro h
      exact ⟨k/2-1,by omega,by omega⟩
    norm_num [orientation,Finset.mem_image,he]
    rw [Nat.even_iff] at he
    omega
  rename_i hn
  cases z
  · norm_num [orientation,Finset.mem_image,hn]
    rw [Nat.even_iff] at hn
    simp only [Nat.even_iff]
    constructor
    · rintro (h|⟨i,hi,he⟩)
      · omega
      omega
    intro h
    by_cases he : k=2
    · exact .inl he
    exact .inr ⟨k/2,by omega,by omega⟩
  norm_num [orientation,Finset.mem_image,hn]

theorem labels_card (d : ℕ) :
    (labels d).card = if Even d then d+1 else (d+3)/2 := by
  unfold labels
  split
  · rename_i he
    rw [Finset.card_union_of_disjoint,
      Finset.card_image_of_injective _ (by intro x y h;simp at h;exact h),
      Finset.card_image_of_injective _ (by intro x y h;simp at h;omega),
      Finset.card_range,Finset.card_range]
    · rw [Nat.even_iff] at he
      omega
    rw [Finset.disjoint_left]
    rintro p hp hq
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨_,_,h⟩ := Finset.mem_image.mp hq
    simp at h
  rename_i hn
  rw [Finset.card_insert_of_notMem,Finset.card_image_of_injective _
      (by intro x y h;simp at h;omega),Finset.card_range]
  · rw [Nat.even_iff] at hn
    omega
  intro h
  obtain ⟨i,_,he⟩ := Finset.mem_image.mp h
  simp at he

end
end StructureCompetition.BinaryForms

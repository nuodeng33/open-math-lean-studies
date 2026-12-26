module

public import CutRanks.High

@[expose] public section
namespace MultiplicationBudget.CutRanks
open Polynomial
noncomputable section

open Module Submodule
open scoped Pointwise

def triangle (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun i => i.1 ≤ i.2

lemma triangle_card (n : ℕ) : 2*(triangle n).card = n*(n+1) := by
  let T := triangle n
  let B := T.image Prod.swap
  have mem (x y : Fin n) : (x,y) ∈ T ↔ x ≤ y := by simp [T,triangle]
  have swap (x y : Fin n) : (x,y) ∈ B ↔ y ≤ x := by
    rw [←mem]
    constructor
    · rintro hj
      obtain ⟨⟨i,j⟩,hin,he⟩ := Finset.mem_image.mp hj
      have hh := congrArg Prod.swap he
      rw [Prod.swap_swap] at hh
      rwa [← show (i,j) = (y,x) from hh]
    exact fun h => Finset.mem_image.mpr ⟨(y,x),h,rfl⟩
  have union : T ∪ B = Finset.univ := by
    ext ⟨x,y⟩
    rw [Finset.mem_union,mem,swap]
    exact iff_of_true (le_total ..) (Finset.mem_univ _)
  have inter : T ∩ B = Finset.univ.image (fun i : Fin n => (i,i)) := by
    ext ⟨x,y⟩
    rw [Finset.mem_inter,mem,swap,←le_antisymm_iff]
    constructor
    · rintro rfl
      exact Finset.mem_image_of_mem _ (Finset.mem_univ x)
    intro h
    obtain ⟨i,_,he⟩ := Finset.mem_image.mp h
    exact (congrArg Prod.fst he).symm.trans (congrArg Prod.snd he)
  have cnt := Finset.card_union_add_card_inter T B
  have bcard : B.card = T.card := Finset.card_image_of_injective _ Prod.swap_injective
  rw [union,inter,Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
    Finset.card_univ,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,bcard] at cnt
  rw [two_mul,Nat.mul_add,mul_one]
  exact cnt.symm

variable {K : Type} [Field K] {n : ℕ}

def family (x : Fin n → K[X]) := span K (Set.range x)

lemma symmetric_square (x : Fin n → K[X]) :
    Bound (family x * family x) (triangle n).card := by
  let y := fun i : ↥(triangle n) => x i.val.1 * x i.val.2
  have h : Bound (span K (Set.range y)) (triangle n).card := by simpa using columns y
  apply h.mono
  rw [family,Submodule.span_mul_span]
  apply Submodule.span_mono
  rintro _ ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
  rcases le_total i j with le|le
  · exact ⟨⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,le⟩⟩,rfl⟩
  exact ⟨⟨(j,i),Finset.mem_filter.mpr ⟨Finset.mem_univ _,le⟩⟩,mul_comm _ _⟩

end
end MultiplicationBudget.CutRanks

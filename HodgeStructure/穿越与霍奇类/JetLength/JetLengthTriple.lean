import JetLengthLaw
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace JetLength
open Finset
variable {I : Type} [DecidableEq I]

theorem flip_sub {A S : Finset I} (ha : A ⊆ S) :
    S \ (S \ A) = A := by
  ext x
  simp only [mem_sdiff]
  have : x ∈ A → x ∈ S := fun h => ha h
  tauto

theorem nested {A T S : Finset I} (ha : A ⊆ T) (ht : T ⊆ S) :
    A ⊆ S ∧ T \ A ⊆ S \ A ∧ A ∪ (T \ A) = T ∧
      (S \ A) \ (T \ A) = S \ T := by
  refine ⟨ha.trans ht, sdiff_subset_sdiff ht (Subset.refl A),union_sdiff_of_subset ha,?_⟩
  ext x
  simp only [mem_sdiff]
  have : x ∈ A → x ∈ T := fun h => ha h
  tauto

theorem side_by_side {A B S : Finset I} (ha : A ⊆ S) (hb : B ⊆ S \ A) :
    A ∪ B ⊆ S ∧ A ⊆ A ∪ B ∧ (A ∪ B) \ A = B := by
  refine ⟨union_subset ha (hb.trans sdiff_subset),subset_union_left,?_⟩
  ext x
  simp only [mem_sdiff,mem_union]
  have : x ∈ B → x ∉ A := fun h => (mem_sdiff.mp (hb h)).2
  tauto

end JetLength

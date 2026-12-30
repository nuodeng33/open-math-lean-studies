import ShoalLayer
import Mathlib.Data.Fintype.BigOperators

namespace LocalArity
open Finset
noncomputable section
variable {R : Type*} [CommRing R] {η : Type} [Fintype η]
  {J : η → Ideal R} {w : η → R}

def separates (J : η → Ideal R) (w : η → R) : Prop :=
  ∀ i, (∀ j, j ≠ i → w j ∈ J i) ∧ (∀ a : R, a * w i ∈ J i → a ∈ J i)

def opposite (w : η → R) : Option η → R := fun j => j.elim (-∑ i, w i) w

theorem coordinate (h : separates J w) (v : η → R) :
    v ∈ relations w (layers J univ) ↔ ∀ i, v i ∈ J i := by
  classical
  change read w v ∈ layers J univ ↔ _
  rw [in_layer]
  constructor
  · intro hv i
    apply (h i).2
    have he := hv i (mem_univ _)
    rw [read,← add_sum_erase _ _ (mem_univ i)] at he
    have hx : ∑ j ∈ univ.erase i, v j * w j ∈ J i := by
      apply (J i).sum_mem
      intro j hj
      exact (J i).mul_mem_left _ ((h i).1 j (mem_erase.mp hj).1)
    simpa using (J i).sub_mem he hx
  · intro hv i _
    apply (J i).sum_mem
    intro j _
    by_cases hj : j = i
    · rw [hj,mul_comm]
      exact (J i).mul_mem_left _ (hv i)
    · exact (J i).mul_mem_left _ ((h i).1 j hj)

theorem common (h : separates J w) :
    coefficients (relations w (layers J univ)) = ⨆ i, J i := by
  classical
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨v,hv,i,rfl⟩
    exact (le_iSup J i : J i ≤ ⨆ j, J j) ((coordinate h v).mp hv i)
  · refine iSup_le fun i a ha => ?_
    apply Ideal.subset_span
    refine ⟨Pi.single i a,(coordinate h _).mpr ?_,i,by simp⟩
    intro j
    by_cases he : j = i
    · simpa [he] using ha
    · simp [he]

theorem opposite_test (w : η → R) (v : Option η → R) :
    read (opposite w) v = read w (recenter R η v) := by
  simp only [read,Fintype.sum_option,opposite,recenter,LinearMap.coe_mk,
    AddHom.coe_mk,Option.elim_none,Option.elim_some,mul_neg,mul_sum,sub_mul,sum_sub_distrib]
  rw [sub_eq_add_neg,add_comm]

theorem opposite_space (w : η → R) (I : Ideal R) :
    relations (opposite w) I = shifted (relations w I) := by
  ext v
  change read (opposite w) v ∈ I ↔ read w (recenter R η v) ∈ I
  rw [opposite_test]

end
end LocalArity

import KSFinalOddReversion

namespace KSFinal
noncomputable section
namespace OddLie


variable {I A : Type*} [Ring A] [Algebra ℚ A]
    (F : Family ℚ I A)

variable [Fintype I] [DecidableEq I]

def vectors := Submodule.span ℚ (Set.range (fun i => F.E i * (F.word Finset.univ).val))

/-- Multiplying an axis by the full volume identifies the top even
    grade with the vector copy in every odd rank. -/
theorem volume_grade (hn : Fintype.card I%2=1) :
    grade F (Fintype.card I-1)=vectors F := by
  apply le_antisymm
  · apply words_le
    intro s hs
    have hc : sᶜ.card=1 := by rw [Finset.card_compl];omega
    obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hc
    have he : Finset.univ.erase i=s := by
      ext j
      have hj : j∉s ↔ j=i := by rw [← Finset.mem_compl,hi,Finset.mem_singleton]
      simp only [Finset.mem_erase,Finset.mem_univ,and_true]
      exact not_iff_not.mp (by simpa using hj.symm)
    rw [← he]
    exact ((erase_letter F i _ (Finset.mem_univ _)).mem (vectors F)).mp
      (Submodule.subset_span ⟨i,rfl⟩)
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact ((erase_letter F i _ (Finset.mem_univ _)).mem _).mpr
    (in_words F _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]))

omit [DecidableEq I] in
theorem vectors_axes (h : propEq (F.word Finset.univ).val (1:A)) :
    vectors F=Submodule.span ℚ (Set.range F.E) := by
  have ht (i : I) := h.mul_left (F.E i)
  simp only [mul_one] at ht
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ((ht i).mem _).mpr (Submodule.subset_span ⟨i,rfl⟩)
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact ((ht i).mem _).mp (Submodule.subset_span ⟨i,rfl⟩)

end OddLie
end
end KSFinal

import JetLengthWords

namespace JetLength

open Finset Module
variable {I B : Type} (K : Type) [Field K] [DecidableEq I] (s : B → Finset I) [Fintype B]

def tab (i : ↥(available s)) := front K s i.val

theorem profile_tab :
    profile (axisLabels K s) = Submodule.span K (Set.range (tab K s)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro y ⟨w,rfl⟩
    rcases row_alternative K s w with h|⟨S,h⟩
    · rw [h]
      exact Submodule.zero_mem _
    rw [h]
    by_cases hs : S ∈ available s
    · exact Submodule.subset_span ⟨⟨S,hs⟩,rfl⟩
    rw [front_missing K s S hs]
    exact Submodule.zero_mem _
  apply Submodule.span_le.mpr
  rintro y ⟨i,rfl⟩
  obtain ⟨w,hw⟩ := front_exists K s i.val
  unfold tab
  rw [← hw]
  exact row_mem _ _

theorem tab_indep : LinearIndependent K (tab K s) := by
  apply Fintype.linearIndependent_iff.mpr
  intro f hf i
  obtain ⟨b,hb⟩ := (active_iff s i.val).mp i.prop
  have he := congrFun (congrFun hf b) i.val
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at he
  rw [Finset.sum_eq_single i] at he
  · simpa [tab,front,hb] using he
  · intro j _ hji
    have h : j.val ≠ i.val := fun hh => hji (Subtype.ext hh)
    simp [tab,front,h]
  simp

end JetLength

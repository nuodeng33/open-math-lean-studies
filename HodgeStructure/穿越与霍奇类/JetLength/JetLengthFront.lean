import JetLengthExact

namespace JetLength

open Finset Module
variable {I B : Type} (K : Type) [Field K] [DecidableEq I] (s : B → Finset I)

def axisLabels (j : I) (b : B) (i : I) : K :=
  if i = j ∧ j ∈ s b then 1 else 0

def front (S : Finset I) : Faces B I K :=
  fun b T => if S=T ∧ S ⊆ s b then 1 else 0

theorem front_empty : front K s ∅ = vacuum := by
  ext b S
  simp [front,vacuum,eq_comm]

theorem step_axis (j : I) (f : Faces B I K) (b : B) (T : Finset I) :
    step (axisLabels K s j) f b T =
      if j ∈ T ∧ j ∈ s b then f b (T.erase j) else 0 := by
  change ∑ i ∈ T, axisLabels K s j b i * f b (T.erase i) = _
  by_cases h : j ∈ T
  · rw [sum_eq_single_of_mem j h]
    · by_cases hs : j ∈ s b <;> simp [axisLabels,h,hs]
    intro i _ hn
    simp [axisLabels,hn]
  rw [ite_eq_right (by simp [h])]
  apply sum_eq_zero
  intro i hi
  have hn : i ≠ j := by grind
  simp [axisLabels,hn]

theorem step_front (j : I) (S : Finset I) :
    step (axisLabels K s j) (front K s S) =
      if j ∈ S then 0 else front K s (insert j S) := by
  ext b T
  rw [step_axis]
  by_cases h : j ∈ S
  · have hn : S ≠ T.erase j := by
      intro he
      rw [he] at h
      simp at h
    simp [h,front,hn]
  rw [ite_eq_right h]
  by_cases ht : j ∈ T
  · have he : insert j S = T ↔ S = T.erase j := by grind
    by_cases hb : j ∈ s b <;> simp [ht,front,he,insert_subset_iff,hb]
  have he : insert j S ≠ T := by grind
  simp [ht,front,he]

end JetLength

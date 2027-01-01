import JetLengthFront

namespace JetLength

open Finset Module
variable {I B : Type} (K : Type) [Field K] [DecidableEq I] (s : B → Finset I)

theorem front_exists (S : Finset I) :
    ∃ w, row (axisLabels K s) w = front K s S := by
  induction S using Finset.induction_on with
  | empty => exact ⟨[], (front_empty K s).symm⟩
  | @insert j A h ih =>
    obtain ⟨w,hw⟩ := ih
    exact ⟨j::w,by rw [row,hw,step_front,ite_eq_right h]⟩

theorem row_alternative (w : List I) :
    row (axisLabels K s) w = 0 ∨ ∃ S, row (axisLabels K s) w = front K s S := by
  induction w with
  | nil => exact Or.inr ⟨∅, (front_empty K s).symm⟩
  | cons i w ih =>
    rw [row]
    rcases ih with h|⟨S,h⟩
    · exact Or.inl (by rw [h,map_zero])
    rw [h,step_front]
    split
    · exact Or.inl rfl
    exact Or.inr ⟨_,rfl⟩

variable [Fintype B]

def available : Finset (Finset I) := univ.biUnion fun b => (s b).powerset

theorem active_iff (S : Finset I) : S ∈ available s ↔ ∃ b, S ⊆ s b := by
  simp [available]

theorem front_missing (S : Finset I) (h : S ∉ available s) :
    front K s S = 0 := by
  ext b T
  have hn : ¬ S ⊆ s b := fun hsub => h ((active_iff s S).mpr ⟨b,hsub⟩)
  simp [front, hn]

end JetLength

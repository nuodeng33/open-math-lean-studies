import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Tactic.Abel

namespace PolarJet

variable {I V W : Type*} [AddCommGroup V] [AddCommGroup W]

/-- Indices are stored in reverse order; the newest one comes first. -/
def faces (f : List I → V) : List I → V
  | [] => 0
  | i :: L => f L - faces (fun K => f (i::K)) L

theorem faces_prepend (f : List I → V) (i : I) (L : List I) :
    faces f (i::L) = f L - faces (fun K => f (i::K)) L := by
  rw [faces]

theorem faces_map (g : V →+ W) (f : List I → V) (L : List I) :
    faces (fun K => g (f K)) L = g (faces f L) := by
  induction L generalizing f with
  | nil => simp [faces]
  | cons i L ih => rw [faces_prepend,faces_prepend f,map_sub,ih (fun K => f (i::K))]

theorem faces_sub (f g : List I → V) (L : List I) :
    faces (fun K => f K - g K) L = faces f L - faces g L := by
  induction L generalizing f g with
  | nil => simp [faces]
  | cons i L ih =>
    rw [faces_prepend,faces_prepend f,faces_prepend g,
      ih (fun K => f (i::K)) (fun K => g (i::K))]
    abel

theorem faces_square (f : List I → V) (L : List I) :
    faces (faces f) L = 0 := by
  induction L generalizing f with
  | nil => rfl
  | cons i L ih =>
    rw [faces_prepend]
    simp only [faces_prepend f i]
    rw [faces_sub f (faces (fun K => f (i::K))),ih]
    abel

end PolarJet

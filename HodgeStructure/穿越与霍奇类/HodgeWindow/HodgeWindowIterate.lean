import HodgeWindowDescend

namespace HodgeWindow

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
  {I : Type*}

variable (D : Operators K V I) (F : Submodule K V)

def transport : List I → V → V
  | [], x => x
  | i::is, x => transport is (D.pull i x)

theorem words (j : ℕ) (x : V) : x ∈ chain D F j ↔
    ∀ is : List I, is.length ≤ j → transport D is x ∈ F := by
  induction j generalizing x with
  | zero =>
    constructor
    · intro h is hlen
      cases is with
      | nil => exact h
      | cons _ _ => simp at hlen
    · intro h
      exact h [] le_rfl
  | succ j ih =>
    rw [keep]
    constructor
    · intro h is hlen
      cases is with
      | nil => exact substart D F j h.1
      | cons i is => exact (ih _).mp (h.2 i) is (Nat.le_of_succ_le_succ hlen)
    · intro h
      refine ⟨(ih x).mpr (fun is g => h is (Nat.le_succ_of_le g)), ?_⟩
      intro i
      exact (ih _).mpr (fun is g => h (i::is) (Nat.succ_le_succ g))

open Module

variable [FiniteDimensional K V]

theorem all_words {x : V} (hx : x ∈ fixed D F) (is : List I) :
    transport D is x ∈ F := by
  induction is generalizing x with
  | nil => exact substart D F (finrank K F) hx
  | cons i is ih => exact ih (fixed_step D F hx i)

theorem finite_test (x : V) : (∀ is : List I, transport D is x ∈ F) ↔
    ∀ is : List I, is.length ≤ finrank K F → transport D is x ∈ F :=
  ⟨fun h is _ => h is, fun h => all_words D F ((words D F _ _).mpr h)⟩

end HodgeWindow

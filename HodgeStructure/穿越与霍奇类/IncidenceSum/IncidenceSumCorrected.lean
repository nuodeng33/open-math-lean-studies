import IncidenceSumTwice

namespace IncidenceSum

open Finset
open scoped Classical

variable {I M : Type*} [AddCommGroup M]
variable {L : I → M →+ M} {B : Finset I → AddSubgroup M} {c : I → Bool}
variable {i : I} {l : List I} {s : Finset I} {x : M}

theorem all_fixed (L : I → M →+ M) (B : Finset I → AddSubgroup M)
    (l : List I) (s : Finset I) :
    hit L B (fun _ => true) l s = B (l.toFinset ∪ s) := by
  apply le_antisymm _ (gain _ _ _ _ _)
  induction l generalizing s with
  | nil => simp [hit]
  | cons i l ih =>
    rw [consume (by rfl)]
    simpa only [List.toFinset_cons, insert_union, union_insert] using ih (insert i s)

theorem fixed_on (L : I → M →+ M) (B : Finset I → AddSubgroup M)
    (c : I → Bool) (l : List I) (s : Finset I) (hc : ∀ j ∈ l, c j = true) :
    hit L B c l s = B (l.toFinset ∪ s) := by
  induction l generalizing s with
  | nil => simp [hit]
  | cons i l ih =>
    rw [consume (hc i (by simp))]
    simpa only [List.toFinset_cons, insert_union, union_insert] using
      ih (insert i s) (fun j hj => hc j (by simp [hj]))

end IncidenceSum

import IncidenceSumScreen

namespace IncidenceSum

open Finset
open scoped Classical

variable {I M : Type*} [AddCommGroup M]
variable {L : I → M →+ M} {B : Finset I → AddSubgroup M} {c : I → Bool}
variable {i : I} {l : List I} {s : Finset I} {x : M}

theorem accept (L : I → M →+ M) (B : Finset I → AddSubgroup M) (c : I → Bool)
    (i : I) (l : List I) (s : Finset I) :
    hit L B c l (insert i s) ≤ hit L B c (i::l) s := by
  cases h : c i with
  | true => rw [consume h]
  | false =>
    intro x hx
    exact (screen h).mpr ⟨x,hx,0,(hit L B c l s).zero_mem,by simp⟩

theorem gain (L : I → M →+ M) (B : Finset I → AddSubgroup M) (c : I → Bool)
    (l : List I) (s : Finset I) :
    B (l.toFinset ∪ s) ≤ hit L B c l s := by
  induction l generalizing s with
  | nil => simp [hit]
  | cons i l ih =>
    apply le_trans _ (accept _ _ _ _ _ _)
    simpa only [List.toFinset_cons, insert_union, union_insert] using ih (insert i s)

end IncidenceSum

import IncidenceSumEven

namespace IncidenceSum

open Finset
open scoped Classical

variable {I M : Type*} [AddCommGroup M]
variable {L : I → M →+ M} {B : Finset I → AddSubgroup M} {c : I → Bool}
variable {i : I} {l : List I} {s : Finset I} {x : M}

theorem universal (hp : Price L B) (l : List I) (c : I → Bool)
    (h : x ∈ hit L B c l ∅) : (2 : ℕ)^loss c l • x ∈ B l.toFinset := by
  simpa using twice hp c l ∅ h

theorem complete (L : I → M →+ M) (B : Finset I → AddSubgroup M)
    (l : List I) :
    hit L B (fun _ => true) l ∅ = B l.toFinset := by
  simpa using all_fixed L B l ∅

theorem lower (l : List I) (c : I → Bool) :
    (2:ℤ)^(marks c l) ∈ hit tick powerGroup c l ∅ := by
  simpa using witness c l ∅

end IncidenceSum

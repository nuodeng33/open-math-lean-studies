import IncidenceSumCorrected

namespace IncidenceSum

open Finset
open scoped Classical

variable {I M : Type*} [AddCommGroup M]
variable {L : I → M →+ M} {B : Finset I → AddSubgroup M} {c : I → Bool}
variable {i : I} {l : List I} {s : Finset I} {x : M}

variable {N : Type*} [AddCommGroup N]

theorem readback (a : M →+ N) (ha : ∀ i z, a (L i z) = 0)
    (h : x ∈ hit L B c l s) :
    ∃ y ∈ B (l.toFinset ∪ s), a y = a x := by
  induction l generalizing s x with
  | nil => exact ⟨x,by simpa [hit] using h,rfl⟩
  | cons i l ih =>
    rw [List.toFinset_cons, insert_union, ← union_insert]
    cases e : c i with
    | true =>
      rw [consume e] at h
      exact ih h
    | false =>
      obtain ⟨y,hy,z,_,rfl⟩ := (screen e).mp h
      rw [map_add, ha, add_zero]
      exact ih hy

theorem same_after (B : Finset I → AddSubgroup M) (c : I → Bool)
    (l : List I) (s : Finset I) (a : M →+ N) (ha : ∀ i z, a (L i z) = 0) :
    (hit L B c l s).map a = (B (l.toFinset ∪ s)).map a := by
  apply le_antisymm
  · rintro _ ⟨y,hy,rfl⟩
    exact readback a ha hy
  · rintro _ ⟨y,hy,rfl⟩
    exact ⟨y,gain L B c l s hy,rfl⟩

end IncidenceSum

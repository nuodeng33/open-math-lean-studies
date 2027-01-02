import IncidenceSumMixed

namespace IncidenceSum

open Finset
open scoped Classical

variable {M A : Type*} [AddCommGroup M] [AddCommGroup A]
variable {l : List (M →+ M)}

theorem transfers (g : Signs l) (R : M →+ A) (T : A →+ M)
    (h : ∀ a, OrbitTest R l (T a) a)
    (H : AddSubgroup M) (B : AddSubgroup A)
    (inv : ∀ f ∈ l, ∀ t ∈ H, f t ∈ H)
    (exc : ∀ a ∈ B, T a ∈ H)
    (p : ∀ z ∈ H, R z ∈ B)
    (sat : ∀ a : A, (2:ℕ)^l.length • a ∈ B → a ∈ B) (a : A) :
    a ∈ B ↔ ∃ y ∈ H, Covered l (T a - y) := by
  refine ⟨fun ha => ⟨T a, exc a ha, ?_⟩, ?_⟩
  · rw [sub_self]
    refine ⟨0,fun _ => 0, by simp, fun i => Fin.elim0 i⟩
  · rintro ⟨y,hy,e⟩
    obtain ⟨x,hx,_,he⟩ := carry g (h a) e H inv hy
    apply sat a
    rw [← he]
    exact p x hx

theorem clears {R : M →+ A} {T : A →+ M} (g : Signs l)
    (h : ∀ a, OrbitTest R l (T a) a) (x : A) :
    (∀ f ∈ l, f (alt l (T x)) = -(alt l (T x))) ∧
      R (alt l (T x)) = (2:ℕ)^l.length • x :=
  ⟨(orbit_complete g (h x)).1, orbit_read (h x)⟩

end IncidenceSum

import IncidenceSumIdeal

namespace IncidenceSum

open Finset
open scoped Classical

variable {M A : Type*} [AddCommGroup M] [AddCommGroup A]
variable {l : List (M →+ M)}

def Signs (l : List (M →+ M)) : Prop :=
    (∀ s ∈ l, ∀ z, s (s z) = z) ∧ (∀ s ∈ l, ∀ t ∈ l, Function.Commute s t)

theorem orbit_complete {R : M →+ A} {z : M} {a : A} (g : Signs l)
    (h : OrbitTest R l z a) :
    (∀ s ∈ l, s (alt l z) = -(alt l z)) ∧
      R (alt l z) = (2:ℕ)^l.length • a ∧
      alt l (alt l z) = (2:ℕ)^l.length • alt l z := by
  have he : ∀ s ∈ l, s (alt l z) = -(alt l z) :=
    fun s hs => sign hs (g.1 s hs) (g.2 s hs) z
  exact ⟨he, orbit_read h, on_sign _ _ he⟩

end IncidenceSum

import IncidenceSumSeparation

namespace IncidenceSum

open Finset
open scoped Classical

variable {M T : Type*} [AddCommGroup M] [AddCommGroup T]

noncomputable def delta (s : M →+ M) : M →+ M := AddMonoidHom.id _ - s

noncomputable def alt : List (M →+ M) → (M →+ M)
  | [] => AddMonoidHom.id _
  | f::l => (alt l).comp (delta f)

theorem delta_apply (s : M →+ M) (z : M) :
    delta s z = z - s z := rfl

theorem alt_cons (s : M →+ M) (l : List (M →+ M)) (z : M) :
    alt (s::l) z = alt l (z - s z) := rfl

theorem commutes {s : M →+ M} {l : List (M →+ M)}
    (h : ∀ t ∈ l, Function.Commute s t) (z : M) :
    s (alt l z) = alt l (s z) := by
  induction l generalizing z with
  | nil => rfl
  | cons f l ih =>
    have e := h f (by simp)
    rw [alt_cons, ih (fun t ht => h t (by simp [ht])), map_sub, e z, alt_cons]

end IncidenceSum

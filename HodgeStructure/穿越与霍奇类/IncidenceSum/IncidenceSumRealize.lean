import IncidenceSumExact

namespace IncidenceSum

open Finset
open scoped Classical

variable {M A : Type*} [AddCommGroup M] [AddCommGroup A]
variable {l : List (M →+ M)}

theorem stationary_zero {f : M →+ M} (hf : f ∈ l) {z : M} (hz : f z = z)
    (h : ∀ t ∈ l, Function.Commute f t) : alt l z = 0 := by
  induction l generalizing z with
  | nil => simp at hf
  | cons t l ih =>
    rcases List.mem_cons.mp hf with e | e
    · subst t
      rw [alt_cons,hz,sub_self,map_zero]
    · rw [alt_cons]
      exact ih e (by rw [map_sub, h t (by simp) z, hz]) (fun t ht => h t (by simp [ht]))

end IncidenceSum

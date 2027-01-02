import IncidenceSumSolve

namespace IncidenceSum

open Finset
open scoped Classical

variable {M T : Type*} [AddCommGroup M] [AddCommGroup T]
variable {s : M →+ M} {l : List (M →+ M)}

theorem sign (hs : s ∈ l) (hi : ∀ z, s (s z) = z)
    (h : ∀ t ∈ l, Function.Commute s t) (z : M) :
    s (alt l z) = -(alt l z) := by
  induction l generalizing z with
  | nil => simp at hs
  | cons f l ih =>
    have e : ∀ t ∈ l, Function.Commute s t := fun t ht => h t (by simp [ht])
    rcases List.mem_cons.mp hs with rfl | hs
    · rw [alt_cons, commutes e, antisymmetric hi, map_neg]
    · exact ih hs e _

theorem on_sign (l : List (M →+ M)) (z : M)
    (h : ∀ t ∈ l, t z = -z) :
    alt l z = (2:ℕ)^l.length • z := by
  induction l with
  | nil => simp [alt]
  | cons f l ih =>
    rw [alt_cons, h f (by simp), sub_neg_eq_add, map_add,
      ih (fun t ht => h t (by simp [ht])), List.length_cons,pow_succ',mul_smul,two_smul]

end IncidenceSum

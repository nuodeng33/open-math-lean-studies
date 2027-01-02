import IncidenceSumBasis

namespace IncidenceSum

open Finset
open scoped Classical

variable {M A : Type*} [AddCommGroup M] [AddCommGroup A]
variable {l : List (M →+ M)}

def OrbitTest (R : M →+ A) (l : List (M →+ M)) (z : M) (a : A) : Prop :=
  match l with
  | [] => R z = a
  | f::t => OrbitTest R t z a ∧ OrbitTest R t (f z) (-a)

theorem orbit_read {R : M →+ A} {z : M} {a : A} (h : OrbitTest R l z a) :
    R (alt l z) = (2:ℕ)^l.length • a := by
  induction l generalizing z a with
  | nil =>
    rw [OrbitTest] at h
    simp [alt,h]
  | cons f l ih =>
    rw [OrbitTest] at h
    rw [alt_cons, map_sub, map_sub, ih h.1, ih h.2, smul_neg,
      sub_neg_eq_add, List.length_cons,pow_succ',mul_smul,two_smul]

end IncidenceSum

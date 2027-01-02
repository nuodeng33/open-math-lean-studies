import IncidenceSumLimit

namespace IncidenceSum

open Finset
open scoped Classical

variable {M A : Type*} [AddCommGroup M] [AddCommGroup A]
variable {l : List (M →+ M)}

theorem trace_zero (g : Signs l) {R : M →+ A} {z : M} {a : A}
    (ho : OrbitTest R l z a) (hz : Covered l z) :
    (2:ℕ)^l.length • a = 0 := by
  rw [← orbit_read ho, silent g hz, map_zero]

theorem carry (g : Signs l) {R : M →+ A} {z y : M} {a : A}
    (ho : OrbitTest R l z a) (he : Covered l (z-y))
    (H : AddSubgroup M) (hh : ∀ f ∈ l, ∀ t ∈ H, f t ∈ H) (hy : y ∈ H) :
    ∃ x ∈ H, (∀ f ∈ l, f x = -x) ∧ R x = (2:ℕ)^l.length • a := by
  have key : ∀ m : List (M →+ M), (∀ f ∈ m, ∀ t ∈ H, f t ∈ H) →
      ∀ v ∈ H, alt m v ∈ H := by
    intro m
    induction m with
    | nil => intro _ v hv; exact hv
    | cons f m ih =>
      intro h v hv
      rw [alt_cons]
      exact ih (fun t ht => h t (by simp [ht])) _ (H.sub_mem hv (h _ (by simp) _ hv))
  have h := orbit_complete g ho
  refine ⟨alt l z, ?_, h.1, h.2.1⟩
  rw [separated g he]
  exact key l hh y hy

end IncidenceSum

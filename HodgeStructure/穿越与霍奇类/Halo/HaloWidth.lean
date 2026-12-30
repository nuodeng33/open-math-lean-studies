import HaloShift
namespace Sections
open Module Submodule
noncomputable section
variable {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A]
namespace Mirror

variable [FiniteDimensional k A]
theorem scalar_pair (m : Ideal A) (r : ℕ) :
    widthR k m r ↔ sides k m r := by
  refine ⟨?_,upper⟩
  intro h I J ho
  exact (gain k m I J ho).trans (h _)

theorem all_pairs (m : Ideal A) (r d : ℕ) (hd : 0<d) :
    widthR k m r ↔ ∀ P Q : Submodule A (Fin d → A),
       vanish P Q → need k m P + need k m Q ≤ d*r :=
  (scalar_pair m r).trans (exact_pair k m r d hd)


end Mirror
end
end Sections

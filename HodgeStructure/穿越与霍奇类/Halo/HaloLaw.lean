import HaloLocal
namespace Sections
open Module Submodule
noncomputable section
variable {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A]
namespace Mirror

variable [FiniteDimensional k A]

theorem arity (z : Aug k A) (r : ℕ) :
    LocalArity.uniform A A (r+1) ↔ (∀ P : Ideal A, need k (nils z) P ≤ r) := by
  rw [LocalArity.exact_width]
  exact ⟨fun h P => force z P r h,short_limit z r⟩

theorem positions (z : Aug k A) (r : ℕ) :
    LocalArity.uniform (Mirror k A) (Mirror k A) (r+1) ↔ widthR k (nils z) r := by
  rw [arity (expand z) r,same_gate]
  rfl

theorem input_and_pairs (z : Aug k A) (r d : ℕ) (hd : 0 < d) :
    LocalArity.uniform (Mirror k A) (Mirror k A) (r+1) ↔
      ∀ P Q : Submodule A (Fin d → A), vanish P Q →
        need k (nils z) P + need k (nils z) Q ≤ d*r :=
  (positions z r).trans (all_pairs _ _ _ hd)

theorem input_and_ideals (z : Aug k A) (r : ℕ) :
    LocalArity.uniform (Mirror k A) (Mirror k A) (r+1) ↔
      ∀ P Q : Ideal A, (∀ x ∈ P, ∀ y ∈ Q, x*y=0) →
        need k (nils z) P + need k (nils z) Q ≤ r :=
  (positions z r).trans (scalar_pair _ _)

end Mirror
end
end Sections

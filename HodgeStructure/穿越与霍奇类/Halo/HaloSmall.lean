import HaloTable
namespace Sections
open Module Submodule
noncomputable section
variable {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A]
namespace Mirror

variable [FiniteDimensional k A] {ι : Type} [Fintype ι]
theorem pin_bound (z : Aug k A) (f : (ι → A) →ₗ[A] A)
    (hp : LocalArity.pin (LinearMap.ker f) (nils z)) :
    Fintype.card ι ≤ need k (nils z) (LinearMap.range f) := by
  have hx := lost (reduce z ι) (f.restrictScalars k) (reduce_onto z ι)
  rw [hidden z f hp,finrank_bot,zero_add,finrank_pi] at hx
  have hy := Submodule.finrank_mono (deep z f)
  have hz : finrank k (LinearMap.range (f.restrictScalars k)) =
      dimK k (LinearMap.range f) := rfl
  rw [hz] at hx
  exact Nat.le_sub_of_add_le (le_trans (Nat.add_le_add_left hy _) hx.le)

theorem short_limit (z : Aug k A) (r : ℕ)
    (h : ∀ P : Ideal A, need k (nils z) P ≤ r) :
    LocalArity.width A A r := by
  intro ι _ f m hm hp
  rw [local_eq z hm] at hp
  exact (pin_bound z f hp).trans (h _)

end Mirror
end
end Sections

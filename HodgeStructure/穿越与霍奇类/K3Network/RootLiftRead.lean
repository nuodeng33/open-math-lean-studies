import RootLiftFibre

namespace KSRootLift

variable {R U M V : Type} [CommRing R]
  [AddCommGroup U] [AddCommGroup M] [AddCommGroup V]
  [Module R U] [Module R M] [Module R V]

variable {s : R} {p : U →ₗ[R] M} {i : M →ₗ[R] V}

variable {N W : Type} [AddCommGroup N] [AddCommGroup W]
    [Module R N] [Module R W] {q : V →ₗ[R] N} {j : N →ₗ[R] W}

/-- Use representatives for the torsion-free module sM. The relation identifying
    fibres is precisely the relation of degree-zero boundaries in the couple. -/
theorem readback (l : Step s p i) (r : Step s q j)
    (m : ∀ x, q x = 0 ↔ ∃ y, i y = x)
    (low : ∀ x, i (p x) = 0 → p x = 0)
    (high : ∀ x, ∃ y, j (q y) = j x)
    (tors : ∃ n : ℕ, ∀ x : N, s^n • x = 0) :
    (∀ n : ℕ, ∀ x : M, s^n • x = 0 → s • x = 0) ∧
    (∀ x y : M, s • s • x = s • s • y → s • x = s • y) ∧
    (∀ x y : M, (∃ z, s • z = x-y) → i x = i y) ∧
    (∀ v, j (q v) = 0 ↔ ∃ x, i x = v) ∧
    (∀ x y, (∃ u, i (p u) = i x-i y) ↔ ∃ z : M, s • (s • z) = s • x - s • y) := by
  exact ⟨power l low, flat l low, cosets l, centre r m high tors, identify l⟩

end KSRootLift
import RootLiftScale
import Mathlib.Algebra.Module.Submodule.Basic

namespace KSRootLift

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
variable {U V : Type} [AddCommGroup U] [AddCommGroup V]
  [Module R U] [Module R V]

theorem escalate (step : M →ₗ[R] M) (F : ℕ → Submodule R M)
    (all : ∀ x, x ∈ F 0)
    (adv : ∀ i x, x ∈ F i → step x ∈ F (i+2)) (n : ℕ) (x : M) :
    step^[n] x ∈ F (2*n) := by
  induction n with
  | zero => simpa using all x
  | succ n ih =>
    rw [Function.iterate_succ_apply',Nat.mul_succ]
    exact adv _ _ ih

variable {d b : U →ₗ[R] M} {e c : M →ₗ[R] V} {h : M →ₗ[R] U} {k : V →ₗ[R] M}

theorem eliminate (w : Window d b e c h k) (F : ℕ → Submodule R M)
    (l : ℕ) (all : ∀ x, x ∈ F 0)
    (last : ∀ n, l < n → ∀ x ∈ F n, x = 0)
    (up : ∀ i x, x ∈ F i → b (h x) ∈ F (i+2))
    (up' : ∀ i x, x ∈ F i → k (c x) ∈ F (i+2)) :
    ∀ x, (e+c) x = 0 ↔ ∃ y, (d+b) y = x := by
  intro x
  constructor
  · intro cl
    let n := l / 2 + 1
    have adv : ∀ i z, z ∈ F i → tail b c h k z ∈ F (i+2) :=
      fun i z hz => (F (i+2)).add_mem (up i z hz) (up' i z hz)
    have bound : l < 2*n := by dsimp [n]; omega
    apply backward w n cl
    exact last _ bound _ (escalate _ F all adv n x)
  · rintro ⟨y,rfl⟩
    exact w.full y

end KSRootLift
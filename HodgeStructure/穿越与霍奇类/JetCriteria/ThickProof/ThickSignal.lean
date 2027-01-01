import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Ring.Basic

/-! The two separate losses of order along vertical components. -/
namespace ThickSignal

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]

theorem double (ρ : M →ₗ[R] N) (f g : R) (θ : M) (b : ℕ)
    (hker : ∀ x, ρ x = 0 → f^b • x = 0)
    (hvis : (g * f^b) • ρ θ = 0) :
    (g * f^(2*b)) • θ = 0 := by
  have hh := hker ((g*f^b) • θ) (by rw [map_smul,hvis])
  rw [← mul_smul,mul_left_comm,← pow_add,← two_mul] at hh
  exact hh

theorem carry (ρ : M →ₗ[R] N) (f : R) (θ : M) (b t : ℕ)
    (I : ℕ → R → Prop)
    (hker : ∀ x, ρ x = 0 → f^b • x = 0)
    (hθ : ∀ y, y • θ = 0 → I (t+2*b) y)
    (step : ∀ j y, I (j+1) (y*f) → I j y)
    (g : R) (hvis : (g * f^b) • ρ θ = 0) : I t g := by
  have strip (a : ℕ) (y : R) (h : I (t+a) (y*f^a)) : I t y := by
    induction a with
    | zero => simpa using h
    | succ a ih =>
      rw [pow_succ,←mul_assoc,←Nat.add_assoc] at h
      exact ih (step _ _ h)
  exact strip _ _ (hθ _ (double ρ f g θ b hker hvis))

theorem branch {J : Type*} (ρ : M →ₗ[R] N) (f : R) (θ : M) (b t : ℕ)
    (I : ℕ → R → Prop) (W : J → R → Prop)
    (hunit : ¬ I t 1)
    (hker : ∀ x, ρ x = 0 → f^b • x = 0)
    (hθ : ∀ y, y • θ = 0 → I (t+2*b) y)
    (step : ∀ j y, I (j+1) (y*f) → I j y)
    (visible : ∀ g, (∀ w, W w g) → (g * f^b) • ρ θ = 0) :
    Nonempty J ∧ (∀ g, (∀ w, W w g) → I t g) := by
  have h (g : R) (h : ∀ w, W w g) :=
    carry ρ f θ b t I hker hθ step g (visible g h)
  refine ⟨?_,h⟩
  by_contra e
  exact hunit (h 1 fun w => (e ⟨w⟩).elim)

end ThickSignal

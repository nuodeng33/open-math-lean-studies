import RootLiftBase

namespace KSRootLift

variable {R U M V : Type} [CommRing R]
  [AddCommGroup U] [AddCommGroup M] [AddCommGroup V]
  [Module R U] [Module R M] [Module R V]

variable {s : R} {p : U →ₗ[R] M} {i : M →ₗ[R] V}

theorem one_step (e : Step s p i) (low : ∀ u, i (p u) = 0 → p u = 0)
    (x : M) (h : s • s • x = 0) : s • x = 0 := by
  obtain ⟨u,hp⟩ := (e.left _).mp h
  have h' : i (p u) = 0 := by rw [hp, right_zero e]
  exact hp.symm.trans (low u h')

theorem power (e : Step s p i) (low : ∀ u, i (p u) = 0 → p u = 0)
    (n : ℕ) (x : M) (h : s^n • x = 0) : s • x = 0 := by
  induction n generalizing x with
  | zero =>
    have z : x = 0 := by simpa using h
    rw [z, smul_zero]
  | succ n ih =>
    rw [pow_succ,mul_smul] at h
    exact one_step e low x (ih _ h)

end KSRootLift
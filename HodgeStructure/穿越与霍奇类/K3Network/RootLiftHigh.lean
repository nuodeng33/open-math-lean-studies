import RootLiftBase

namespace KSRootLift

variable {R U M V : Type} [CommRing R]
  [AddCommGroup U] [AddCommGroup M] [AddCommGroup V]
  [Module R U] [Module R M] [Module R V]

variable {s : R} {p : U →ₗ[R] M} {i : M →ₗ[R] V}

theorem climb (e : Step s p i) (high : ∀ x, ∃ u, i (p u) = i x)
    (x : M) (n : ℕ) : ∃ y : M, s • x = s^(n+1) • y := by
  induction n generalizing x with
  | zero => exact ⟨x,by simp⟩
  | succ n ih =>
    obtain ⟨u,h⟩ := high x
    obtain ⟨y,hy⟩ := (e.right (x-p u)).mp (by rw [map_sub,h,sub_self])
    obtain ⟨z,hz⟩ := ih y
    refine ⟨z, ?_⟩
    rw [pow_succ',mul_smul,← hz,hy,smul_sub,left_zero e,sub_zero]

theorem high_zero (e : Step s p i) (high : ∀ x, ∃ u, i (p u) = i x)
    (tors : ∃ n : ℕ, ∀ x : M, s^n • x = 0) (x : M) : s • x = 0 := by
  obtain ⟨n,h⟩ := tors
  obtain ⟨y,hy⟩ := climb e high x n
  rw [hy,pow_succ',mul_smul,h,smul_zero]

end KSRootLift
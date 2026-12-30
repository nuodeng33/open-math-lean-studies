import ReuseReturn
import ReuseKernel

open Module
noncomputable section
namespace Reuse

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]


variable {E L : Type*} [AddCommGroup E] [Module K E] [AddCommGroup L] [Module K L]

theorem cuts [FiniteDimensional K V] {W : Submodule K V} {R : Submodule K E}
    (b : W →ₗ[K] L) (K₀ : ℕ)
    (h : K₀ < finrank K (LinearMap.range b))
    (make : ∀ x ∈ R, x ≠ 0 → ∃ S : End K V, ∃ c : ∀ u ∈ W, S u ∈ W,
      (∀ u, b (S.restrict c u) = 0) ∧ finrank K (LinearMap.ker S) ≤ K₀) :
    R = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  change x = 0
  by_contra hn
  obtain ⟨S,c,hz,hk⟩ := make x hx hn
  exact h.not_ge ((rank_obstruction c b hz).trans hk)

theorem recovers [FiniteDimensional K V] [IsAlgClosed K] [CharZero K]
    {A : Submodule K E} (R : Submodule K (Module.Dual K E))
    (rad : ∀ ℓ ∈ R, ∀ a ∈ A, ℓ a = 0) {v : V} (hv : v ≠ 0)
    (use : ∀ ℓ ∈ R, ℓ ≠ 0 → ∃ u : End K V, u v = v ∧
      ∀ n : ℕ, 0 < n → n ≤ finrank K V →
        ∃ a ∈ A, ℓ a = LinearMap.trace K V (u^n)) :
    R = ⊥ := by
  apply eq_bot_iff.mpr
  intro ℓ hℓ
  change ℓ = 0
  by_contra hn
  obtain ⟨u,hu,read⟩ := use ℓ hℓ hn
  obtain ⟨a,ha,w⟩ := expose A ℓ hv u hu read
  exact w (rad ℓ hℓ a ha)

end Reuse
end

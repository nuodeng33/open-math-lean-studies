import QuadForceIrreducible

namespace QuadForce

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : Form K V)
variable {I : Type*} (ρ : I → V ≃ₗ[K] V)
variable [FiniteDimensional K V] [CharZero K] [Nontrivial V]

theorem four_forces (h : preserves B ρ) (h4 : four B ρ)
    (hs : split ρ) (hfd : fixed_part ρ)
    (L : Submodule K (Module.End K V)) (hl : stable ρ L)
    (hsw : ∀ A, A ∈ L → skew B A)
    (hzero : (∀ A, A ∈ L → A = 0) → (Set.range ρ).Finite) :
    ¬(Set.range ρ).Finite ∧
    (∀ A : Module.End K V, (∀ i v, A (ρ i v) = ρ i (A v)) →
      ∃ t : K, ∀ v, A v = t • v) ∧
    (∀ A, A ∈ L ↔ skew B A) := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  exact ⟨infinite_image B ρ h h4 hfd, commutant B ρ h h4,
    stable_full B ρ h h4 hs h2 L hl hsw (positive B ρ h h4 hfd L hzero)⟩

omit [Nontrivial V] in
theorem strict_failure (h : preserves B ρ) (hs : split ρ)
    (L : Submodule K (Module.End K V)) (hl : stable ρ L)
    (hsw : ∀ A, A ∈ L → skew B A) (hn : ∃ A, A ∈ L ∧ A ≠ 0)
    (hw : ∃ A, skew B A ∧ A ∉ L) : ¬four B ρ := by
  intro h4
  obtain ⟨A,ha,hna⟩ := hw
  exact hna ((stable_full B ρ h h4 hs two_ne_zero L hl hsw hn A).mpr ha)

end QuadForce

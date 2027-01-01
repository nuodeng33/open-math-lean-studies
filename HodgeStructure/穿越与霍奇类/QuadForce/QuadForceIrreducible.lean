import QuadForceTwo

namespace QuadForce

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : Form K V)
variable {I : Type*} (ρ : I → V ≃ₗ[K] V)
variable [FiniteDimensional K V] [CharZero K] [Nontrivial V]

def distinguishes (A : Module.End K V) : Prop :=
  (∃ u, u ≠ 0 ∧ A u = 0) ∧ (∃ v, v ≠ 0 ∧ A v = v)

def fixed_part : Prop :=
  (Set.range ρ).Finite →
    ∃ A : Module.End K V, (∀ i v, A (ρ i v) = ρ i (A v)) ∧ distinguishes A

omit [FiniteDimensional K V] [CharZero K] [Nontrivial V] in
theorem not_distinct {A : Module.End K V} {t : K} (ht : ∀ v, A v = t • v) :
    ¬distinguishes A := by
  rintro ⟨⟨u,hu,he⟩,v,hv,hv'⟩
  have hz : t = 0 := (smul_eq_zero.mp ((ht u).symm.trans he)).resolve_right hu
  rw [ht,hz,zero_smul] at hv'
  exact hv hv'.symm

theorem infinite_image (h : preserves B ρ) (h4 : four B ρ) (hfd : fixed_part ρ) :
    ¬(Set.range ρ).Finite := by
  intro hfin
  obtain ⟨A,hc,ha⟩ := hfd hfin
  obtain ⟨t,ht⟩ := commutant B ρ h h4 A hc
  exact not_distinct ht ha

theorem positive (h : preserves B ρ) (h4 : four B ρ) (hfd : fixed_part ρ)
    (L : Submodule K (Module.End K V))
    (hzero : (∀ A, A ∈ L → A = 0) → (Set.range ρ).Finite) :
    ∃ A, A ∈ L ∧ A ≠ 0 := by
  by_contra! ht
  exact infinite_image B ρ h h4 hfd (hzero ht)

end QuadForce

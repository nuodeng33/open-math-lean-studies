import QuadForceFrame

namespace QuadForce

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : Form K V)
variable {I : Type*} (ρ : I → V ≃ₗ[K] V)

theorem scalar_skew [FiniteDimensional K V] (h : preserves B ρ) (hf : four B ρ)
    {P : Module.End K (Module.End K V)} (hp : compatible ρ P) (hi : into B P)
    (h2 : (2 : K) ≠ 0) : ∃ t : K, ∀ A, skew B A → P A = t • A := by
  obtain ⟨t,ht⟩ := common_gen B ρ h hf hp hi h2
  obtain ⟨u,v,hu⟩ := complete B
  refine ⟨t,fun A ha => ?_⟩
  have hsum := twice B hu ha
  have hs := congrArg P hsum
  rw [map_sum,map_smul] at hs
  simp only [ht,← Finset.smul_sum,hsum, smul_comm t (2:K)] at hs
  exact smul_right_injective _ h2 hs.symm

theorem fixed_scalar {P : Module.End K (Module.End K V)} {t : K}
    (ht : ∀ A, skew B A → P A = t • A)
    {A : Module.End K V} (ha : skew B A) (hn : A ≠ 0) (hp : P A = A) :
    t = 1 := by
  have hs : (t - 1) • A = 0 := by rw [sub_smul,one_smul,← ht A ha,hp,sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hs).resolve_right hn)

end QuadForce

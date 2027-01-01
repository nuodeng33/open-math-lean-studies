import QuadForceApply

namespace QuadForce

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : Form K V)
variable {I : Type*} (ρ : I → V ≃ₗ[K] V)

theorem stable_full [FiniteDimensional K V] (h : preserves B ρ)
    (hf : four B ρ) (hs : split ρ) (h2 : (2 : K) ≠ 0)
    (L : Submodule K (Module.End K V)) (hl : stable ρ L)
    (hsw : ∀ A, A ∈ L → skew B A) (hn : ∃ A, A ∈ L ∧ A ≠ 0) :
    ∀ A, A ∈ L ↔ skew B A := by
  obtain ⟨P,hp,hinto,hfix⟩ := projector ρ hs hl
  obtain ⟨t,ht⟩ := scalar_skew B ρ h hf hp (fun A => hsw _ (hinto A)) h2
  obtain ⟨A,hA,hne⟩ := hn
  have hone := fixed_scalar B ht (hsw _ hA) hne (hfix _ hA)
  intro C
  refine ⟨hsw C,fun hC => ?_⟩
  have hz := hinto C
  rwa [ht C hC,hone,one_smul] at hz

theorem can_choose [Nontrivial V] :
    ∃ u v, B.b u v ≠ 0 := by
  obtain ⟨u,hu⟩ := exists_ne (0:V)
  by_contra! neg
  exact hu (B.sep u (neg u))

end QuadForce

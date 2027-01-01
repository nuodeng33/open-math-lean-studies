import QuadForceValues

namespace QuadForce

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : Form K V)
variable {I : Type*} (ρ : I → V ≃ₗ[K] V)

theorem common_gen (h : preserves B ρ) (hf : four B ρ)
    {P : Module.End K (Module.End K V)} (hp : compatible ρ P) (hi : into B P)
    (h2 : (2 : K) ≠ 0) : ∃ t : K, ∀ u v, P (gen B u v) = t • gen B u v := by
  obtain ⟨c,hc⟩ := common_value B ρ h hf hp hi
  refine ⟨c / 2,fun u v => read B fun z w => ?_⟩
  rw [LinearMap.smul_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
  apply mul_left_cancel₀ h2
  rw [hc, ← mul_assoc, mul_div_cancel₀ c h2]

theorem dual_surjective [FiniteDimensional K V] : Function.Surjective B.b := by
  let e := Module.finBasis K V
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank _).mp
  · intro x y h
    exact detect B fun z => by rw [h]
  · exact (Module.finrank_eq_card_basis e).trans
      (Module.finrank_eq_card_basis e.dualBasis).symm

theorem complete [FiniteDimensional K V] :
    ∃ u v : Fin (Module.finrank K V) → V, ∀ z, (∑ i, B.b (u i) z • v i) = z := by
  let f := Module.finBasis K V
  have hp : ∀ i, ∃ u, B.b u = f.coord i := fun i => dual_surjective B (f.coord i)
  choose u hu using hp
  refine ⟨u, f, fun z => ?_⟩
  simp only [hu,Module.Basis.coord_apply,Module.Basis.sum_repr]

end QuadForce

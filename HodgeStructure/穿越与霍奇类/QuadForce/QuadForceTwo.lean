import QuadForceBilinear

namespace QuadForce

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : Form K V)
variable {I : Type*} (ρ : I → V ≃ₗ[K] V)
variable [FiniteDimensional K V] [CharZero K] [Nontrivial V]

theorem two_of_four (h : preserves B ρ) (h4 : four B ρ)
    {F : V →ₗ[K] V →ₗ[K] K} (hF : ∀ i x y, F (ρ i x) (ρ i y) = F x y) :
    ∃ t : K, ∀ x y, F x y = t * B.b x y := by
  obtain ⟨a,b,c,he⟩ := h4 _ (same_expansion B ρ h hF)
  simp only [expanded] at he
  let d : K := Module.finrank K V
  have hd : d ≠ 0 := Nat.cast_ne_zero.mpr (Module.finrank_pos (R := K) (M := V)).ne'
  refine ⟨(d * a + b + c) / d,fun x y => ?_⟩
  apply mul_left_cancel₀ hd
  rw [← mul_assoc d (_ / d), mul_div_cancel₀ _ hd]
  exact contract B he x y

theorem commutant (h : preserves B ρ) (h4 : four B ρ)
    (A : Module.End K V) (hc : ∀ i v, A (ρ i v) = ρ i (A v)) :
    ∃ t : K, ∀ v, A v = t • v := by
  have hp : ∀ i x y, B.b.comp A (ρ i x) (ρ i y) = B.b.comp A x y := by
    intro i x y
    rw [LinearMap.comp_apply,LinearMap.comp_apply,hc,h]
  obtain ⟨t,ht⟩ := two_of_four B ρ h h4 hp
  refine ⟨t,fun x => detect B fun y => ?_⟩
  rw [map_smul,LinearMap.smul_apply,smul_eq_mul]
  exact ht x y

end QuadForce

import QuadForceTest

namespace QuadForce

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : Form K V)
variable {I : Type*} (ρ : I → V ≃ₗ[K] V)

theorem cancel_sign (e a b c x y t s u v : K) (he : e * e = 1) :
    a * x * y + b * t * s + c * u * v -
      e * (a * x * (e * y) + b * v * (e * u) + c * (e * s) * t) =
    (b - c) * (t * s - u * v) := by
  calc
    _ = a * x * y + b * t * s + c * u * v -
        e * e * (a * x * y + b * v * u + c * s * t) := by ring
    _ = _ := by rw [he]; ring

theorem common_value (h : preserves B ρ) (hf : four B ρ)
    {P : Module.End K (Module.End K V)} (hp : compatible ρ P) (hi : into B P) :
    ∃ t : K, ∀ u v z w,
      2 * B.b (P (gen B u v) z) w = t * B.b (gen B u v z) w := by
  obtain ⟨a,b,c,ha⟩ := four_eval B ρ h hf hp
  refine ⟨b - c, fun u v z w => ?_⟩
  rw [← skew_sym B (hi _),ha,ha,gen_value]
  rw [B.swap z w, B.swap z v, B.swap v w]
  exact cancel_sign _ _ _ _ _ _ _ _ _ _ B.sq

end QuadForce

import QuadForceEquivariant

namespace QuadForce

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : Form K V)
variable {I : Type*} (ρ : I → V ≃ₗ[K] V)

def four : Prop := ∀ F : Fourth K V, same ρ F →
  ∃ a b c : K, ∀ u v z w, F u v z w =
      a * B.b u v * B.b z w + b * B.b u z * B.b v w + c * B.b z v * B.b u w

def into (P : Module.End K (Module.End K V)) : Prop := ∀ A, skew B (P A)

theorem four_eval (h : preserves B ρ) (hf : four B ρ)
    {P : Module.End K (Module.End K V)} (hp : compatible ρ P) :
    ∃ a b c : K, ∀ u v z w,
      B.b (P (gen B u v) z) w =
      a * B.b u v * B.b z w + b * B.b u z * B.b v w + c * B.b z v * B.b u w :=
  hf _ (measured B ρ h hp)

theorem skew_sym {A : Module.End K V} (h : skew B A) (z w : V) :
    B.b (A z) w - B.ε * B.b (A w) z = 2 * B.b (A z) w := by
  have hh := h z w
  rw [B.swap (A w) z] at hh
  rw [sub_eq_add_neg, ← eq_neg_of_add_eq_zero_left hh,two_mul]

end QuadForce

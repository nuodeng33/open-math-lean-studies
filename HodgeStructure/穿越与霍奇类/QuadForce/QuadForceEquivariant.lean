import QuadForceOperator

namespace QuadForce

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : Form K V)
variable {I : Type*} (ρ : I → V ≃ₗ[K] V)

def preserves : Prop := ∀ i x y, B.b (ρ i x) (ρ i y) = B.b x y

def compatible (P : Module.End K (Module.End K V)) : Prop :=
  ∀ i A, P ((ρ i).conj A) = (ρ i).conj (P A)

def same (F : Fourth K V) : Prop :=
  ∀ i u v z w, F (ρ i u) (ρ i v) (ρ i z) (ρ i w) = F u v z w

theorem gen_transport (h : preserves B ρ) (i : I) (u v : V) :
    gen B (ρ i u) (ρ i v) = (ρ i).conj (gen B u v) := by
  apply LinearMap.ext
  intro z
  obtain ⟨x,rfl⟩ := (ρ i).surjective z
  rw [LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply,gen_at,h,h,
    gen_at,map_sub,map_smul,map_smul]

theorem measured (h : preserves B ρ) {P : Module.End K (Module.End K V)}
    (hp : compatible ρ P) : same ρ (measure B P) := by
  intro i u v z w
  change B.b ((P (gen B (ρ i u) (ρ i v))) (ρ i z)) (ρ i w) = B.b ((P (gen B u v)) z) w
  rw [gen_transport B ρ h,hp,LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply,h]

end QuadForce

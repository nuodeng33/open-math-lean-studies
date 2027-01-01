import QuadForceContract

namespace QuadForce

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : Form K V)
variable {I : Type*} (ρ : I → V ≃ₗ[K] V)

def amplify (F : V →ₗ[K] V →ₗ[K] K) : Fourth K V where
  toFun u := (F u).smulRight B.b
  map_add' := by
    intro u v
    apply LinearMap.ext
    intro z
    change F (u + v) z • B.b = F u z • B.b + F v z • B.b
    rw [map_add,LinearMap.add_apply,add_smul]
  map_smul' := by
    intro a u
    apply LinearMap.ext
    intro z
    change F (a • u) z • B.b = a • F u z • B.b
    rw [map_smul,LinearMap.smul_apply,smul_eq_mul,smul_smul]

theorem expanded (F : V →ₗ[K] V →ₗ[K] K) (u v z w : V) :
    amplify B F u v z w = F u v * B.b z w := rfl

theorem same_expansion (h : preserves B ρ) {F : V →ₗ[K] V →ₗ[K] K}
    (hF : ∀ i x y, F (ρ i x) (ρ i y) = F x y) :
    same ρ (amplify B F) := by
  intro i u v z w
  rw [expanded,expanded,hF,h]

end QuadForce

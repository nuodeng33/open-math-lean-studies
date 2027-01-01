import QuadForcePair

namespace QuadForce

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : Form K V)

theorem gen_left_scalar (c : K) (u v : V) :
    gen B (c • u) v = c • gen B u v := by
  ext z
  rw [gen_at,map_smul,LinearMap.smul_apply,smul_eq_mul,LinearMap.smul_apply,gen_at,
    smul_sub,smul_smul c (B.b u z),smul_comm c (B.b z v)]

theorem gen_right_scalar (c : K) (u v : V) :
    gen B u (c • v) = c • gen B u v := by
  ext z
  rw [gen_at,map_smul,smul_eq_mul,LinearMap.smul_apply,gen_at,
    smul_sub,smul_smul c (B.b z v),smul_comm c (B.b u z)]

def genₗ : V →ₗ[K] V →ₗ[K] Module.End K V where
  toFun u := {
    toFun := gen B u
    map_add' := gen_right B u
    map_smul' := fun c v => gen_right_scalar B c u v
  }
  map_add' u v := LinearMap.ext fun w => gen_left B u v w
  map_smul' c u := LinearMap.ext fun v => gen_left_scalar B c u v

abbrev Fourth (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :=
  V →ₗ[K] V →ₗ[K] V →ₗ[K] V →ₗ[K] K

def measure (P : Module.End K (Module.End K V)) : Fourth K V where
  toFun u := {
    toFun v := B.b.comp (P (gen B u v))
    map_add' := by
      intro v w
      rw [gen_right,map_add,LinearMap.comp_add]
    map_smul' := by
      intro c v
      rw [gen_right_scalar,map_smul,LinearMap.comp_smul]
      rfl
  }
  map_add' := by
    intro v w
    apply LinearMap.ext
    intro u
    simp only [gen_left,LinearMap.add_apply,map_add,LinearMap.comp_add]
    rfl
  map_smul' := by
    intro c u
    apply LinearMap.ext
    intro v
    simp only [gen_left_scalar,RingHom.id_apply,map_smul,LinearMap.comp_smul,
      LinearMap.smul_apply]
    rfl

end QuadForce

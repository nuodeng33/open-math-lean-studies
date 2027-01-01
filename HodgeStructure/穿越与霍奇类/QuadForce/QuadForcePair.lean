import QuadForceForm

namespace QuadForce

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : Form K V)

def skew (A : Module.End K V) : Prop := ∀ z w, B.b (A z) w + B.b z (A w) = 0

def gen (u v : V) : Module.End K V := (B.b u).smulRight v - (B.b.flip v).smulRight u

theorem gen_at (u v z : V) :
    gen B u v z = B.b u z • v - B.b z v • u := rfl

theorem gen_value (u v z w : V) :
    B.b (gen B u v z) w = B.b u z * B.b v w - B.b z v * B.b u w := by
  rw [gen_at,map_sub,LinearMap.sub_apply,map_smul,map_smul,
    LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul]

theorem gen_skew (u v : V) : skew B (gen B u v) := by
  intro z w
  rw [gen_value,gen_at,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  rw [B.swap v w, B.swap u z, mul_mul_mul_comm B.ε _ B.ε, B.sq, one_mul]
  ring

theorem gen_left (u u' v : V) : gen B (u + u') v = gen B u v + gen B u' v := by
  ext z
  simp only [gen_at,LinearMap.add_apply,map_add,add_smul,smul_add]
  abel

theorem gen_right (u v v' : V) : gen B u (v + v') = gen B u v + gen B u v' := by
  ext z
  simp only [gen_at,LinearMap.add_apply,map_add,add_smul,smul_add]
  abel

end QuadForce

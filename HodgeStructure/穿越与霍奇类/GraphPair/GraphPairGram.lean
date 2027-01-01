import GraphPairPlane

namespace GraphPair

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

theorem plane_skew {q : Form V} {J : Module.End ℚ V} (hj : Skew q J)
    (h x y z : ℚ) : Skew (form q h) (plane J h x y z) := by
  unfold Skew at hj
  intro v w
  simp only [form_eq,plane_eq,map_add,map_sub,map_smul,LinearMap.add_apply,
    LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,hj]
  ring

def length (b h x y z : ℚ) := b*x^2 + h*y^2 + h*b*z^2

theorem plane_square {J : Module.End ℚ V} {b : ℚ} (hj : Square J b)
    (h x y z : ℚ) : Square (plane J h x y z) (length b h x y z) := by
  unfold Square at hj
  intro v
  ext <;> simp only [plane_eq,length,map_add,map_smul,map_sub,hj,Prod.smul_fst,
    Prod.smul_snd] <;> module

end GraphPair

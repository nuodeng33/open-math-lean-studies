import TiltInverseJoint

namespace TiltInverse

open LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable {E C G : Module.End ℚ V} {v : ℕ → V} {n : ℕ}

def adjSum (E C G : Module.End ℚ V) : Module.End ℚ V := C*E*C + G*E*G

theorem down_square {x y : V} {a : ℚ} (up : E x = y) (dn : C y = a • x) :
    (C*E*C) y = a^2 • x := by
  rw [mul_apply_eq_comp,mul_apply_eq_comp,dn,map_smul,up,map_smul,dn,smul_smul,pow_two]

theorem adj_step {z : ℚ} {i : ℕ} {x y : V} (up : E x = y)
    (l : C y = coeff z n i • x) (lt : G y = coeff z n (n-i) • x) :
    adjSum E C G y = weight z n i • x := by
  unfold adjSum weight
  rw [LinearMap.add_apply,down_square up l,down_square up lt,add_smul]

theorem with_adj (A : Subalgebra ℚ (Module.End ℚ V))
    (e : E ∈ A) (c : C ∈ A) (g : G ∈ A) : adjSum E C G ∈ A :=
  A.add_mem (A.mul_mem (A.mul_mem c e) c) (A.mul_mem (A.mul_mem g e) g)

end TiltInverse

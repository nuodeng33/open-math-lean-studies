import TransitTangent

namespace Transit
variable {V : Type*} [AddCommGroup V]
variable {Q : Form ℤ V} {D : Submodule ℤ V} {x : V} {m n : ℤ}
variable {p : ℕ} [Fact p.Prime] {z i : ℤ} {u y : V}

theorem scale_q (hd : (i : ZMod p)*z=1) (x u : V) :
    (Q.q (x+i • u) : ZMod p) = (i : ZMod p)^2*Q.q (z • x+u) := by
  rw [pencil,Q.sum,Q.hom,Q.mul]
  simp only [Int.cast_add,Int.cast_mul,Int.cast_pow]
  linear_combination -(((i : ZMod p)*z+1)*Q.q x + i*Q.b x u)*hd

theorem scale_b (hd : (i : ZMod p)*z=1) (x u y : V) :
    (Q.b (x+i • u) y : ZMod p) = (i : ZMod p)*Q.b (z • x+u) y := by
  rw [Q.add,Q.mul,Q.add,Q.mul]
  simp only [Int.cast_add,Int.cast_mul]
  linear_combination -(Q.b x y : ZMod p)*hd

theorem affine_mod (hu : u ∈ D) (hy : y ∈ D) (hz : (z : ZMod p) ≠ 0)
    (hq : (Q.q (z • x+u) : ZMod p) = 0) (hb : (Q.b (z • x+u) y : ZMod p) ≠ 0) :
    slot Q D x p := by
  obtain ⟨d,hd⟩ := mul_back hz
  apply residue_slot (p:=p) (D.smul_mem d hu) hy
  · rw [scale_q hd,hq,mul_zero]
  · rw [scale_b hd]
    exact mul_ne_zero (left_ne_zero_of_mul (hd ▸ one_ne_zero : (d:ZMod p)*z≠0)) hb

end Transit

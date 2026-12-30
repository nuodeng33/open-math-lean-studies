import TransitFinite

namespace Transit
variable {V : Type*} [AddCommGroup V]
variable {Q : Form ℤ V} {D : Submodule ℤ V} {x : V} {m n : ℤ}
variable {p : ℕ} [Fact p.Prime] {z i : ℤ} {u y : V}

theorem homogeneous (hu : u ∈ D) (hy : y ∈ D)
    (hq : (Q.q (z • x+u) : ZMod p) = 0)
    (hb : (Q.b (z • x+u) (i • x+y) : ZMod p) ≠ 0) : slot Q D x p := by
  by_cases hz : (z:ZMod p) = 0
  · rw [Q.sum,Q.hom,Q.mul] at hq
    simp only [Int.cast_add,Int.cast_mul,Int.cast_pow,hz,zero_pow (by decide : 2≠0),
      zero_mul,zero_add] at hq
    rw [Q.add,Q.mul,Int.cast_add,Int.cast_mul,hz,zero_mul,zero_add] at hb
    exact slide_exists hu hy hq hb
  · by_cases e : (Q.b (z • x+u) y : ZMod p)=0
    · rw [b_add Q _ (i • x),b_mul,Int.cast_add,Int.cast_mul,e,add_zero] at hb
      have h := diagonal Q (z • x+u)
      have h' := congrArg (fun t : ℤ => (t : ZMod p)) h
      change (Q.b _ _ : ZMod p) = ↑(2*Q.q (z • x+u)) at h'
      rw [b_add Q _ (z • x),b_mul,Int.cast_add,Int.cast_mul,Int.cast_mul,hq,mul_zero] at h'
      apply affine_mod hu hu hz hq
      intro g
      rw [g,add_zero] at h'
      exact (mul_ne_zero hz (right_ne_zero_of_mul hb)) h'
    · exact affine_mod hu hy hz hq e

end Transit

import TransitPrime

namespace Transit
variable {V : Type*} [AddCommGroup V]
variable {Q : Form ℤ V} {D : Submodule ℤ V} {x : V} {m n : ℤ}
variable {p : ℕ} [Fact p.Prime] {z i : ℤ} {u y : V}

theorem slide (hu : u ∈ D) (hy : y ∈ D) (hq : (Q.q u : ZMod p)=0)
    (hw : (Q.b (x+y) u : ZMod p)≠0) : slot Q D x p := by
  obtain ⟨d,hd⟩ := mul_back hw
  let l := -Q.q (x+y)*d
  apply residue_slot (p:=p) (D.add_mem hy (D.smul_mem l hu)) hu
  · rw [←add_assoc,pencil]
    simp only [l,Int.cast_add,Int.cast_mul,Int.cast_neg,Int.cast_pow,hq]
    linear_combination -(Q.q (x+y) : ZMod p)*hd
  · rw [←add_assoc,Q.add,Q.mul,diagonal]
    simpa only [Int.cast_add,Int.cast_mul,hq,mul_zero,add_zero] using hw

theorem slide_exists (hu : u ∈ D) (hy : y ∈ D) (hq : (Q.q u : ZMod p)=0)
    (hw : (Q.b u (i • x+y) : ZMod p)≠0) : slot Q D x p := by
  by_cases h : (Q.b x u : ZMod p)=0
  · apply slide (p:=p) hu hy hq
    rw [Q.add,Int.cast_add,h,zero_add]
    rw [Q.sym,Q.add,Q.mul,Int.cast_add,Int.cast_mul,h,mul_zero,zero_add] at hw
    exact hw
  · apply slide (p:=p) hu D.zero_mem hq
    rwa [add_zero]

end Transit

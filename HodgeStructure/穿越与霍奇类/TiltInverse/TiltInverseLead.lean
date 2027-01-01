import TiltInverseDyn

namespace TiltInverse

open LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable {E C G : Module.End ℚ V} {v : ℕ → V} {n : ℕ}
variable {D : Module.End ℚ V} {d : ℕ → V}

theorem unique_chain (h : Simple D d) {w : ℕ} (u : d (w+1)=0) (t : d (w+2)=0)
    (h0 : Sees D (w+2) (d 0)) (h1 : Sees D w (d 1)) : ∀ i, d i = 0 := by
  have a := h0 (first_zero h u t)
  have b := h1 (next_zero h u a)
  rintro (_|i)
  · exact a
  rw [expand h i,a,map_zero,diff,Nat.zero_add,b,a,map_zero,sub_zero,
    map_zero,smul_zero,zero_add]

theorem scaled_power (z : ℚ) (D : Module.End ℚ V) (i : ℕ) (x : V) :
    ((z • D)^i) x = z^i • (D^i) x := by
  induction i with
  | zero => rw [pow_zero,pow_zero,pow_zero,one_smul]
  | succ i ih =>
    rw [pow_succ',mul_apply_eq_comp,ih,LinearMap.smul_apply,map_smul,
        smul_smul,← pow_succ',← mul_apply_eq_comp,← pow_succ']

theorem scaled_sees {w : ℕ} {x : V} (h : Sees D w x) {z : ℚ} (hz : z ≠ 0) :
    Sees (z • D) w x := by
  intro he
  rw [scaled_power] at he
  exact h ((smul_eq_zero.mp he).resolve_left (pow_ne_zero w hz))

end TiltInverse

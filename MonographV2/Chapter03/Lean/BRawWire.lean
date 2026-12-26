import BRawSlots

/-! Compatibility with the unmodified ordered raw wire. -/
namespace MultiplicationBudget.BRawRing
open Polynomial OrderedB
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 1800000

variable {K : Type} [CommRing K] [Nontrivial K]

omit [Nontrivial K] in
theorem value_raw (w : Slots K) : (parse w).value = raw w := by
  have hb : ((X*X+C (w 0)*X) * (X*X+C 0*X)) = quartic (w 0) := by
    rw [map_zero,quartic]
    ring
  let u := quartic (w 0)
  let f := (parse w).chain
  let s := f.old
  let d := s.old
  let o := d.old
  have ho : (u+C (w 2)*X+C (w 1+1)*(X*X)) *
      (u+C (w 3)*X+C (w 1)*(X*X)) = o.V := by
    change _ = (u+second (w 2,w 1+1))*(u+second (w 3,w 1))
    simp only [second,join_apply,first,LinearMap.coe_mk,AddHom.coe_mk,smul_eq_C_mul,
      sq,add_assoc]
  have hd : (u+C (w 7)*X+C (w 8)*(X*X)) *
      (o.V+C (w 4)*X+C (w 5)*(X*X)+C (w 6)*u) = d.V := by
    rw [mul_comm]
    change _ = (o.V+third (w 0) ((w 4,w 5),w 6))*(u+second (w 7,w 8))
    simp only [third,second,join_apply,first,LinearMap.coe_mk,AddHom.coe_mk,smul_eq_C_mul,
      sq,add_assoc]
    rfl
  have hs : (o.V+C (w 13)*X+C (w 14)*(X*X)+C (w 15)*u) *
      (d.V+C (w 9)*X+C (w 10)*(X*X)+C (w 11)*u+C (w 12)*o.V) = s.V := by
    rw [mul_comm]
    change _ = (d.V+o.frame (((w 9,w 10),w 11),w 12)) *
      (o.V+third (w 0) ((w 13,w 14),w 15))
    simp only [Oct.frame,third,second,join_apply,first,LinearMap.coe_mk,AddHom.coe_mk,
      smul_eq_C_mul,sq,add_assoc]
    rfl
  have hf : (d.V+C (w 21)*X+C (w 22)*(X*X)+C (w 23)*u+C (w 24)*o.V) *
      (s.V+C (w 16)*X+C (w 17)*(X*X)+C (w 18)*u+C (w 19)*o.V+C (w 20)*d.V) = f.V := by
    rw [mul_comm]
    change _ = (s.V+d.frame ((((w 16,w 17),w 18),w 19),w 20)) *
      (d.V+o.frame (((w 21,w 22),w 23),w 24))
    simp only [Dodec.frame,Oct.frame,third,second,join_apply,first,LinearMap.coe_mk,
      AddHom.coe_mk,smul_eq_C_mul,sq,add_assoc]
    rfl
  rw [raw_wire]
  change ((X*X+C (w 0)*X) * (X*X+C 0*X)) = u at hb
  simp only [Rank32.wire,coefficients,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,
    Fin.isValue,hb,ho,hd,hs,hf]
  change C (w 25)+f.frame (((((((w 26,w 27),w 28),w 29),w 30),w 31),w 32)) = _
  simp only [Final.frame,Twenty.frame,Dodec.frame,Oct.frame,third,second,join_apply,first,
    LinearMap.coe_mk,AddHom.coe_mk,smul_eq_C_mul,sq,add_assoc]
  rfl

lemma raw_height (w : Slots K) : (raw w).natDegree ≤ 32 := by
  rw [←value_raw]
  exact (parse w).bound

omit [Nontrivial K] in
theorem write_value (p : Data K) : raw (write p) = p.value := by
  rw [←value_raw,parse_write]

end
end MultiplicationBudget.BRawRing

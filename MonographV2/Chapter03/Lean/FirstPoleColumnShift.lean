import FirstPoleRadical

/-! Shift only the constant of the actual last factor. The projection
annihilates the quadratic term without requiring this constant to
belong to the valuation ring. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000


variable {K : Type} [Field K]

theorem constant_remainder {Y T D : K[X]} (hy : Centered Y 32)
    (ht : Centered T 12) (hd : Centered D 12) {c : K} (h : D=T+C c) :
    Y%ₘD=Y%ₘT - C c*pOf Y T + C (c^2)*vOf Y T := by
  let P := pOf Y T
  let V := vOf Y T
  let B := Y%ₘT-C c*P+C (c^2)*V
  let H := P+(T-C c)*V
  have hb : B.natDegree≤11 := by
    have o : (Y%ₘT).natDegree≤11 :=
      Nat.le_of_lt_succ (rem_bound ht.monic ht.degree (by decide))
    have p : P.natDegree≤11 := Nat.le_of_lt_succ (p_bound ht)
    have v : V.natDegree≤11 := (v_top hy ht).degree.le.trans (by decide)
    exact bound_add_same (bound_sub_same o ((natDegree_C_mul_le ..).trans p))
      ((natDegree_C_mul_le ..).trans v)
  have eq : Y=B+D*H := by
    have e : Y%ₘT + T*P + T*T*V=Y := v_decompose _ _
    rw [h]
    unfold B H
    rw [map_pow]
    linear_combination -e
  have zero : (D*H)%ₘD=0 := (modByMonic_eq_zero_iff_dvd hd.monic).mpr (dvd_mul_right D H)
  have stays : B%ₘD=B := (modByMonic_eq_self_iff hd.monic).mpr
    (degree_lt_of_bound hb hd.monic hd.degree (by decide))
  have same := congrArg (fun Z : K[X] => Z%ₘD) eq
  change Y%ₘD=(B+D*H)%ₘD at same
  rw [add_modByMonic,stays,zero,add_zero] at same
  exact same

variable [CharZero K]

theorem cut_free_actual (z : AffineB.Labels K) (d : K) (j : ℕ) (hj : 4<j ∨ j=3) :
    let Y := AffineB.F z
    let T := freeFactor z d
    let V := vOf Y T
    cut V j (Y%ₘAffineB.twelfth z)=0 := by
  let w := origInput z
  let Y := AffineB.F z
  let T := sectionT Y w
  have hy : Centered Y 32 := AffineB.F_top _
  have ok := sectionT_ok hy w
  have hv : vOf Y (freeFactor z d)=secV Y w-C (2*w.t) :=
    (gauge_shift hy ok.cent ok.L7 w.t d w.s w.r).1
  have he : (vOf Y (freeFactor z d)).coeff j=(secV Y w).coeff j := by
    rw [hv,coeff_sub,coeff_C,ite_eq_right (by omega),sub_zero]
  change cut (vOf Y (freeFactor z d)) j (Y%ₘAffineB.twelfth z)=0
  rw [cut,he]
  exact cut_original z j hj

theorem cut_constant_equation (z : AffineB.Labels K) (d : K) (j : ℕ) (hj : 4<j ∨ j=3) :
    let Y := AffineB.F z
    let T := freeFactor z d
    let V := vOf Y T
    ((origInput z).c-d)*cut V j (pOf Y T)=cut V j (Y%ₘT) := by
  let Y := AffineB.F z
  let T := freeFactor z d
  let V := vOf Y T
  let c := (origInput z).c-d
  have ht : Centered T 12 := freeFactor_center z d
  have hv : Centered V 8 := v_top (AffineB.F_top _) ht
  have h : AffineB.twelfth z=T+C c := by
    have e := freeFactor_sub z (origInput z).c d
    rw [freeFactor_actual] at e
    exact sub_eq_iff_eq_add'.mp e
  have eq : Y%ₘAffineB.twelfth z=Y%ₘT-C c*pOf Y T+C (c^2)*V :=
    constant_remainder (AffineB.F_top _) ht (AffineB.twelfth_top _) h
  have zero : cut V j (Y%ₘAffineB.twelfth z)=0 := cut_free_actual z d j hj
  have t : cut V j V=0 := by rw [cut,hv.top,one_mul,sub_self]
  rw [eq,cut_add,cut_sub,cut_scale,cut_scale,t,mul_zero,add_zero] at zero
  exact (sub_eq_zero.mp zero).symm

#print axioms constant_remainder
#print axioms cut_free_actual
#print axioms cut_constant_equation
end
end MultiplicationBudget.BReflection.GeometricMass.Tail

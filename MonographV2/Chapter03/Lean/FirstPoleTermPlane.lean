import FirstPoleColumnShift
import FirstPoleTheta

/-! The displacement in the constant of the twelfth factor can
be put entirely in a linear expression in the octic correction.
The identity holds in the original coordinates, before reduction. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2250000
set_option maxRecDepth 20000

variable {K : Type} [Field K]

theorem remainder_transport {Y T D : K[X]} (hy : Centered Y 32)
    (ht : Centered T 12) (hd : Centered D 12) {c : K} (h : D=T+C c) :
    Y%ₘT + C c*T*vOf Y T=Y%ₘD+C c*(Y/ₘD) := by
  let V := vOf Y T
  let P := pOf Y T
  have r : Y%ₘD=Y%ₘT-C c*P+C (c^2)*V := constant_remainder hy ht hd h
  have e : Y%ₘT+T*P+T*T*V=Y := v_decompose _ _
  have q : Y/ₘD=P+(T-C c)*V := by
    apply mul_left_cancel₀ hd.monic.ne_zero
    have z := modByMonic_add_div Y D
    rw [r,h,map_pow] at z
    rw [h]
    linear_combination z-e
  rw [r,q,map_pow]
  change Y%ₘT+C c*T*V=_
  ring

theorem low_plus_scaled {P Q : K[X]} (a : K) (p : lowSpace P)
    (q : lowSpace Q) : lowSpace (P+C a*Q) := by
  refine ⟨bound_add_same p.1 ((natDegree_C_mul_le ..).trans q.1),?_⟩
  rw [coeff_add,coeff_C_mul,p.2,q.2,mul_zero,add_zero]

variable [CharZero K]

def beta (z : AffineB.Labels K) := (origInput z).u-2*(origInput z).t

theorem free_octic (z : AffineB.Labels K) (d : K) :
    let w := origInput z
    let Y := AffineB.F z
    let T := freeFactor z d
    let V := vOf Y T
    let W := wOf Y T
    V-AffineB.octic z = C w.x*wbar V W + C (beta z) := by
  let w := origInput z
  let Y := AffineB.F z
  let B := sectionT Y w
  let T := freeFactor z d
  let V := vOf Y T
  let W := wOf Y T
  have hv : V=vOf Y B-C (2*w.t) := (free_difference z d).1
  have hw : W=wOf Y B := (free_difference z d).2.1
  have h6 : V.coeff 6=(vOf Y B).coeff 6 :=
    (free_upper_entries z d).1 6 (by decide)
  have h5 : V.coeff 5=(vOf Y B).coeff 5 :=
    (free_upper_entries z d).1 5 (by decide)
  have hx : vOf Y B-(C w.x*wbar (vOf Y B) (wOf Y B)+C w.u)=AffineB.octic z :=
    (original_factors z).1
  have hu : wbar V W=wbar (vOf Y B) (wOf Y B) := by
    unfold wbar
    rw [hw,h6,h5]
  change V-AffineB.octic z=C w.x*wbar V W+C (w.u-2*w.t)
  rw [hu,hv,map_sub,←hx]
  ring

theorem actual_scaled_rows (z : AffineB.Labels K) (d : K) :
    let w := origInput z
    let c := w.c-d
    let Y := AffineB.F z
    let T := freeFactor z d
    let U := wbar (vOf Y T) (wOf Y T)
    lowSpace ((Y%ₘT+T*(C (c*w.x)*U+C (c*beta z)))%ₘAffineB.octic z) := by
  intro w c Y T U
  let V := vOf Y T
  let D := AffineB.twelfth z
  let B := AffineB.octic z
  let H := D+C (z 5)*B+AffineB.adj z
  let J := C (z 10)+C c*H-C c*T
  let E := AffineB.residual z+C c*AffineB.term z
  have he : lowSpace E := low_plus_scaled c (orig_res_low z) (orig_term_low z)
  have hD : D=T+C c := sub_eq_iff_eq_add'.mp
    (show D-T=C c by rw [show D = freeFactor z w.c from (freeFactor_actual z).symm]; exact freeFactor_sub z w.c d)
  have eq : Y%ₘT+C c*T*V=Y%ₘD+C c*(Y/ₘD) :=
    remainder_transport (AffineB.F_top _) (freeFactor_center _ _) (AffineB.twelfth_top _) hD
  have hq : Y/ₘD=B*H+AffineB.term z := orig_quot
  have hR : Y%ₘD=C (z 10)*B+AffineB.residual z := orig_rem
  rw [hq,hR] at eq
  have oct : V-B=C w.x*U+C (beta z) := free_octic z d
  have ht : C (c*w.x)*U+C (c*beta z)=C c*(V-B) := by
    rw [oct,map_mul,map_mul]
    ring
  have hz : Y%ₘT+T*(C (c*w.x)*U+C (c*beta z))=E+B*J := by
    rw [ht]
    unfold E J
    linear_combination eq
  have v : Centered B 8 := AffineB.octic_top z
  have h1 : (B*J)%ₘB=0 := (modByMonic_eq_zero_iff_dvd v.monic).mpr (dvd_mul_right _ _)
  have h2 : E%ₘB=E := (modByMonic_eq_self_iff v.monic).mpr
    (degree_lt_of_bound he.1 v.monic v.degree (by decide))
  change lowSpace ((Y%ₘT+T*(C (c*w.x)*U+C (c*beta z)))%ₘB)
  rw [hz,add_modByMonic,h1,h2,add_zero]
  exact he

#print axioms remainder_transport
#print axioms free_octic
#print axioms actual_scaled_rows
end
end MultiplicationBudget.BReflection.GeometricMass.Tail

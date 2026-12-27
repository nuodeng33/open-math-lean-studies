import FirstPoleRatioOnly
import FirstPoleTheta

/-! Reduction of the remaining large-scale chart. The quotient by the
actual octic has a low remainder after division by a nonzero scale. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

variable {K : Type} [Field K]

def shiftPair (V W : K[X]) (b : K) := wbar V W+C b
def adjustL (W L B G : K[X]) (x : K) := L-C x*(B-W*G)

theorem shiftPair_top (V W : K[X]) (b : K) : Centered (shiftPair V W b) 4 :=
  (wbar_top V W).add (by rw [natDegree_C];decide)

theorem adjust_degree {V W L B : K[X]} {b x : K}
    (hv : Centered V 8) (hw : Centered W 4) (hl : L.natDegree≤6)
    (e : V-B=C x*shiftPair V W b) :
    (B-W*shiftPair V W b).natDegree≤4 ∧
    (adjustL W L B (shiftPair V W b) x).natDegree≤6 := by
  have f : B-W*shiftPair V W b =
      V-W*wbar V W-C b*W-C x*shiftPair V W b := by
    unfold shiftPair at e ⊢
    linear_combination -e
  have h : (B-W*shiftPair V W b).natDegree≤4 := by
    rw [f]
    exact bound_sub_same (bound_sub_same (wbar_mul_slots hv hw).1
      ((natDegree_C_mul_le ..).trans hw.degree.le))
      ((natDegree_C_mul_le ..).trans (shiftPair_top _ _ _).degree.le)
  exact ⟨h,bound_sub_same hl ((natDegree_C_mul_le ..).trans (h.trans (by decide)))⟩

theorem adjust_equation {T W L V B G R : K[X]} {a x : K}
    (hb : Centered B 8) (ha : a≠0)
    (ht : T=L+V*W) (hv : V-B=C x*G)
    (low : lowSpace ((R+T*(C a*G))%ₘB)) :
    lowSpace ((C a⁻¹*R + adjustL W L B G x * G)%ₘB) := by
  have eq : C a⁻¹*(R+T*(C a*G))=
      (C a⁻¹*R+adjustL W L B G x*G)+B*(W*G+C x*G) := by
    have r : C a⁻¹*C a=(1 : K[X]) := by rw [←map_mul,inv_mul_cancel₀ ha,map_one]
    rw [mul_add,show C a⁻¹*(T*(C a*G))=T*G by
      rw [show C a⁻¹*(T*(C a*G))=(C a⁻¹*C a)*(T*G) by ring,r,one_mul]]
    unfold adjustL
    linear_combination G*ht+W*G*hv
  have tr := congrArg (fun P : K[X] => P%ₘB) eq
  change (C a⁻¹*(R+T*(C a*G)))%ₘB=
    ((C a⁻¹*R+adjustL W L B G x*G)+B*(W*G+C x*G))%ₘB at tr
  rw [add_modByMonic,self_mul_modByMonic hb.monic,add_zero,scale_remainder hb] at tr
  rw [←tr]
  exact ⟨(natDegree_C_mul_le ..).trans low.1,by rw [coeff_C_mul,low.2,mul_zero]⟩

variable [CharZero K]

theorem large_reduction (z : AffineB.Labels K) (d : K) :
    let w := origInput z
    let T := freeFactor z d
    let Y := AffineB.F z
    let V := vOf Y T
    let W := wOf Y T
    let L := lOf Y T
    let B := AffineB.octic z
    let a := (w.c-d)*w.x
    let b := (w.c-d)*beta z/a
    let G := shiftPair V W b
    let Q := adjustL W L B G w.x
    a≠0 → V-B=C w.x*G ∧ Q.natDegree≤6 ∧
      lowSpace ((C a⁻¹*(Y%ₘT) + Q*G)%ₘB) := by
  intro w T Y V W L B a b G Q ha
  have e : a*b=(w.c-d)*beta z := mul_div_cancel₀ _ ha
  have h : w.x*b=beta z := by
    apply mul_left_cancel₀ (show w.c-d≠0 from fun hc => ha (by change (w.c-d)*w.x=0;rw [hc,zero_mul]))
    rw [←mul_assoc]
    exact e
  have v : V-B=C w.x*G := by
    have eq : V-B=C w.x*wbar V W+C (beta z) := free_octic z d
    rw [eq,←h,map_mul]
    exact (mul_add _ _ _).symm
  have t : Centered T 12 := freeFactor_center _ _
  have y : Centered Y 32 := AffineB.F_top _
  refine ⟨v,(adjust_degree (v_top y t) (w_top y t) (free_upper_entries z d).2.2 v).2,?_⟩
  have dec : T=L+V*W := (modByMonic_add_div _ _).symm
  apply adjust_equation (AffineB.octic_top _) ha dec v
  have t' : C a*G=C a*wbar V W+C ((w.c-d)*beta z) := by
    rw [←e,map_mul C a b]
    exact mul_add (C a) (wbar V W) (C b)
  rw [t']
  exact actual_scaled_rows z d

#print axioms adjust_degree
#print axioms adjust_equation
#print axioms large_reduction
end
end MultiplicationBudget.BReflection.GeometricMass.Tail

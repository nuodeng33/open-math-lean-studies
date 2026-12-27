import SecondPoleLinkCubicOriginal

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB MultiplicationBudget.StagesB
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 14000
variable {R : Type} [CommRing R] [Nontrivial R] [Algebra ℚ R]

/-- At either a unit x with H zero or a square-zero tangent x, the
twelfth correction E annihilates x.  It changes the high quotient by
a multiple of the *moving* octic plus a term of degree at most two. -/
theorem reciprocal_on_zero_section {Y : R[X]} (hy : Centered Y 32) (w : RowInput R)
    (hx : w.x*(w.x*hOf Y (sectionT Y {w with x:=0}))=0)
    (j : ℕ) (hj : 4<j ∨ j=3) :
    let Z := sectionT Y {w with x:=0}
    let Q := Y/ₘZ
    let V := vOf Y Z
    let U := wbar V (wOf Y Z)
    (secS Y {w with c:=0,s:=0,r:=0,u:=0}).coeff j=
      (shiftR0 Q V).coeff j+w.x*(shiftR1 Q V U).coeff j+
      w.x^2*(shiftR2 Q V U).coeff j+w.x^3*(shiftR3 Q V U).coeff j := by
  let z := {w with t:=0,c:=0,s:=0,r:=0,u:=0}
  let T := sectionT Y w
  let Z := sectionT Y {w with x:=0}
  let Q := Y/ₘZ
  let V := vOf Y Z
  let U := wbar V (wOf Y Z)
  let D := V-C w.x*U
  let e := w.x*hOf Y Z
  let E := C (-half e)*X^3
  let J := Y/ₘT-Q+E*V
  obtain ⟨_,hv,hw,_⟩ := zero_section_shifts hy w
  change vOf Y T=V at hv
  change wOf Y T=wOf Y Z at hw
  have hq : secQuot Y z=Y/ₘT := by
    change Y/ₘ(T+C 0*wOf Y T+C 0*X^2+C 0*X+C 0)=Y/ₘT
    simp only [map_zero,zero_mul,add_zero]
  have hc : secC Y z=D := by
    change vOf Y T-(C w.x*wbar (vOf Y T) (wOf Y T)+C 0)=D
    rw [map_zero,add_zero,hv,hw]
  have hd : Centered D 8 := hc ▸ secC_center hy z
  have hz : Centered Z 12 := section_center _ _
  have hdE : E.natDegree≤3 := monomial_bound _ _
  have ht : T=Z+E := by
    rw [show T=sectionT Y w from rfl,actual_original_x_section hy w]
    change Z-C (half e)*X^3=Z+C (-half e)*X^3
    rw [map_neg,neg_mul,sub_eq_add_neg]
  have hJ : J.natDegree≤2 := by
    unfold J
    rw [ht]
    exact twelfth_displacement_bound (b:=2) hy hz hdE (by decide) (by decide) (by decide)
  have hE : E*C w.x=0 := by
    have he : (-half e)*w.x=0 := by
      rw [neg_mul,half,mul_assoc,mul_comm e,show w.x*e=0 from hx,mul_zero,neg_zero]
    unfold E
    rw [mul_right_comm,←map_mul,he,map_zero,zero_mul]
  have hq' : Y/ₘT=Q+J-D*E := by
    unfold J D
    linear_combination -U*hE
  have hm := (modByMonic_eq_self_iff hd.monic).mpr
    (degree_lt_of_bound hJ hd.monic hd.degree (by decide))
  have hQ : Centered Q 20 := div_centered hy hz (by decide) (by decide)
  dsimp only
  rw [erase_t hy w j hj]
  change (secS Y z).coeff j=_
  rw [secS,hq,hc,hq',sub_modByMonic,self_mul_modByMonic hd.monic,sub_zero,
    add_modByMonic,hm,coeff_add,coeff_eq_zero_above hJ (by omega : 2<j),add_zero]
  exact variable_octic_high hQ.degree.le (v_top hy hz) (wbar_top _ _) _ _ hj

#print axioms reciprocal_on_zero_section
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

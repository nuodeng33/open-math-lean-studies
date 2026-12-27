import FirstPoleUnits
import FirstPoleQRead
import FirstPoleAxisRowFormula

/-! Read the eleventh, seventh and fifth coefficients of the quotient when the first multiplier has zero residue. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

variable [CharZero K] [Algebra PencilField K] {A : ValuationSubring K}
theorem zero_upper (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (eq : oddScale A.valuation x=A.valuation (parameter K))
    (hx : A.valuation (origInput x.val).x<1)
    (h0 : view A (parameter K) (shiftR0 (AffineB.F x.val/ₘsectionT (AffineB.F x.val)
       (origInput x.val)) (secV (AffineB.F x.val) (origInput x.val))) 5=0) :
    let τ := parameter K
    let w := origInput x.val
    let Y := AffineB.F x.val
    let T := sectionT Y w
    let V := vOf Y T
    let P := pOf Y T
    view A τ P 11=0 ∧ view A τ P 7=0 ∧ view A τ P 5=view A τ P 8*view A τ V 5 := by
  intro τ w Y T V P
  let W := wOf Y T
  let L := lOf Y T
  have hn : τ≠0 := parameter_ne K
  have hy : Centered Y 32 := AffineB.F_top _
  have ok : SectionOK Y w T := sectionT_ok hy w
  have sc := scaled_divisions hc x ht
  rw [eq] at sc
  obtain ⟨_,_,v,p,k,l,_⟩ := sc
  have tiny := reads.of_lt hx
  have r11 : reads A (P.coeff 11/τ) 0 := by
    rw [show P.coeff 11=w.x*hOf Y T from ok.P11,mul_div_assoc]
    simpa only [zero_mul] using tiny.mul (Tangent.theta_data hn v k)
  have a := high_eq_seven hy w
  have z : (secS Y w).coeff 7=0 := congrFun (original_rows x.val) 0
  have e : P.coeff 7=V.coeff 4*P.coeff 11-
      w.x*(L.coeff 3-W.coeff 2*L.coeff 5-W.coeff 1*L.coeff 6) := by
    change (secS Y w).coeff 7=P.coeff 7+
      w.x*(L.coeff 3-W.coeff 2*w.g-W.coeff 1*w.f)-V.coeff 4*w.x*hOf Y T at a
    rw [show P.coeff 11=w.x*hOf Y T from ok.P11,
      show L.coeff 5=w.g from ok.L5,show L.coeff 6=w.f from ok.L6]
    rw [z] at a
    linear_combination -a
  have r7 : reads A (P.coeff 7/τ) 0 := by
    have a4 : reads A (V.coeff 4) (view A τ V 4) := reads.even v (by decide)
    have a3 : reads A (L.coeff 3/τ) (view A τ L 3) := reads.odd hn l (by decide)
    have b2 : reads A (W.coeff 2) (view A τ W 2) := reads.even k (by decide)
    have b1 : reads A (W.coeff 1/τ) (view A τ W 1) := reads.odd hn k (by decide)
    have a5 : reads A (L.coeff 5/τ) (view A τ L 5) := reads.odd hn l (by decide)
    have a6 : reads A (L.coeff 6) (view A τ L 6) := reads.even l (by decide)
    rw [e,show (V.coeff 4*P.coeff 11-w.x*(L.coeff 3-W.coeff 2*L.coeff 5-W.coeff 1*L.coeff 6))/τ=
      V.coeff 4*(P.coeff 11/τ)-w.x*(L.coeff 3/τ-W.coeff 2*(L.coeff 5/τ)-W.coeff 1/τ*L.coeff 6) by ring]
    simpa only [zero_mul,mul_zero,sub_zero] using
      (a4.mul r11).sub (tiny.mul ((a3.sub (b2.mul a5)).sub (b1.mul a6)))
  refine ⟨(reads.odd (i:=11) hn p (by decide)).2.symm.trans r11.2,
    (reads.odd (i:=7) hn p (by decide)).2.symm.trans r7.2,?_⟩
  have h9 : P.coeff 9=V.coeff 6*P.coeff 11 := by rw [ok.P9,ok.P11,mul_assoc]
  have q0 : (shiftR0 (Y/ₘT) V).coeff 5=P.coeff 5-
      (P.coeff 11*V.coeff 2+(P.coeff 8-P.coeff 11*V.coeff 5)*V.coeff 5) :=
    slot_R0 hy ok.cent ok.P10 h9 5 (by decide)
  have p5 : reads A (P.coeff 5/τ) (view A τ P 5) := reads.odd hn p (by decide)
  have p8 : reads A (P.coeff 8) (view A τ P 8) := reads.even p (by decide)
  have v2 : reads A (V.coeff 2) (view A τ V 2) := reads.even v (by decide)
  have v5 : reads A (V.coeff 5/τ) (view A τ V 5) := reads.odd hn v (by decide)
  have n := (p5.sub ((r11.mul v2).add ((p8.sub ((reads.of_lt
    (((p 11).2 (by decide)).trans_lt hc.small)).mul (reads.of_le (v 5).1))).mul v5))).2
  simp only [zero_mul,zero_add,sub_zero] at n
  change view A τ (shiftR0 (Y/ₘT) V) 5=0 at h0
  rw [view,layer_odd _ _ (by decide),q0,sub_div,add_div,
    show P.coeff 11*V.coeff 2/τ=P.coeff 11/τ*V.coeff 2 by ring,
    mul_div_assoc (P.coeff 8-P.coeff 11*V.coeff 5)] at h0
  exact sub_eq_zero.mp (n.symm.trans h0)

#print axioms zero_upper
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail

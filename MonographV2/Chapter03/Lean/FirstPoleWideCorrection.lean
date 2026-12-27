import FirstPoleWideDirection
import FirstPoleWideTheory
import FirstPoleWideRowThree

/-! The common tenth entry of the twelfth factor, and two zero entries when the normalized linear displacement vanishes. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

section
variable [CharZero K] [Algebra PencilField K] {A : ValuationSubring K}

theorem tenth_slot
    (x : AffineB.Fiber (target K dst₁)) {ω : K} :
    let a := origInput x.val
    let Y := AffineB.F x.val
    let T := sectionT Y a
    let V := vOf Y T
    let W := wOf Y T
    let L := lOf Y T
    let P := pOf Y T
    let v := view A ω V
    let w := view A ω W
    Window A ω T V W L P (Y%ₘT) a.t a.c a.s a.r a.t⁻¹ →
    firstK v w=0 →
    8*red A ((AffineB.twelfth x.val).coeff 10)=3*red A (constants K 30) := by
  intro a Y T V W L P v w h k
  have hy : Centered Y 32 := AffineB.F_top _
  obtain ⟨j,_,n,_,_⟩ := actual_second_H_constant hy a
  have e : V.coeff 6+W.coeff 2=a.a := by
    change V.coeff 6=Y.coeff 30-2*a.a at j
    change W.coeff 2=3*a.a-Y.coeff 30 at n
    linear_combination j+n
  have q := ((reads.even (i:=6) h.good.v0 (by decide)).add
    (reads.even (i:=2) h.good.w (by decide))).2
  change red A (V.coeff 6+W.coeff 2)=v 6+w 2 at q
  rw [e] at q
  have t : red A (Y.coeff 30)=3*v 6+2*w 2 :=
    (leading_read hy a h.ne h.good.v0 h.good.w).1.2
  have y : red A (Y.coeff 30)=red A (constants K 30) := by
    have j : layer A (parameter K) 30 (Y.coeff 30)=red A (constants K 30) :=
      target_readout A x 30
    rwa [layer_even _ _ (by decide)] at j
  change 8*red A a.a=_
  rw [q,←y,t]
  unfold firstK at k
  linear_combination -k

#print axioms tenth_slot
end

section
variable [CharZero K] [Algebra PencilField K] {A : ValuationSubring K}

theorem horizontal_actual (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁))
    {ω : K}
    (large : A.valuation (parameter K)<A.valuation ω) :
    let a := origInput x.val
    let Y := AffineB.F x.val
    let T := sectionT Y a
    let V := vOf Y T
    let W := wOf Y T
    let L := lOf Y T
    let P := pOf Y T
    let v := view A ω V
    let w := view A ω W
    let l := view A ω L
    let p := view A ω P
    let z := a.t⁻¹
    Window A ω T V W L P (Y%ₘT) a.t a.c a.s a.r z → 
    A.valuation (z^2*a.c)<1 →
    firstK v w=0 → red A (z*a.s)=0 → red A (z*a.r/ω)=0 →
    v 5=0 → w 1=0 → directionJ w l=0 ∧ p 11=0 := by
  let : CharZero (ResidueField A) := residual_charZero hc
  intro a Y T V W L P v w l p z h m k ex ey b g
  have ok : SectionOK Y a T := sectionT_ok (AffineB.F_top _) _
  have sy := shadow_zero_of_small h.ne
    (target_grade A.valuation (A.valuation (parameter K)) hc x le_rfl) large
  have gy := target_grade A.valuation (A.valuation ω) hc x large.le
  have front := h.top_odd ok.cent gy sy
  change p 11= -3*v 5*Tangent.Front.intercept (v 6) (v 4) (v 2) (w 2) (w 0)-
      v 5*l 6+2*l 5*w 2-2*l 3 at front
  simp only [b,mul_zero,zero_mul,sub_zero,zero_add] at front
  have e := h.seventh_limit m
  change directionJ w l-p 11-firstK v w*l 5-directionL v w*l 6+
    2*red A (z*a.s)*l 5+2*red A (z*a.r/ω)*l 6=0 at e
  simp only [k,ex,ey,directionL,b,g,zero_mul,mul_zero,sub_zero,add_zero] at e
  unfold directionJ at e ⊢
  simp only [g,zero_mul,sub_zero] at e ⊢
  exact ⟨by linear_combination (front+e)/3,by linear_combination (front-2*e)/3⟩

#print axioms horizontal_actual
end

end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail

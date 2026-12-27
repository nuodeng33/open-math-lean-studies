import FirstPoleWideDirection
import FirstPoleWideThrough
import FirstPoleWideUpper

/-! At a nonzero linear direction the original auxiliary parameter must have a pole. The seventh normalized column is not set to zero. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 4450000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

variable [CharZero K] [Algebra PencilField K] {A : ValuationSubring K}

theorem vertical_actual (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    {ω : K} (scale : A.valuation ω=oddScale A.valuation x)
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
    A.valuation (z^2*a.c)<1 → firstK v w=0 → directionH v w=0 →
    red A (z*a.s)=0 → red A (z*a.r/ω)≠0 →
    1<A.valuation a.x ∧ l 6=0 ∧ directionJ w l=0 ∧ p 11=0 ∧
      A.valuation (z*a.c)≤1 ∧ A.valuation a.s≤1 ∧
      l 5=2*red A (z*a.c)*red A (z*a.r/ω) ∧
      2*red A a.s*red A (z*a.r/ω)= -directionN v p := by
  let : CharZero (ResidueField A) := residual_charZero hc
  intro a Y T V W L P v w l p z h m k d ex ny
  have f : l 6=0 := h.vertical_sixth m ny
  have jp : directionJ w l=p 11 := by
    have e := h.seventh_limit m
    change directionJ w l-p 11-firstK v w*l 5-directionL v w*l 6+
      2*red A (z*a.s)*l 5+2*red A (z*a.r/ω)*l 6=0 at e
    simpa only [k,f,ex,zero_mul,mul_zero,add_zero,sub_zero,sub_eq_zero] using e
  obtain ⟨p0,n0⟩ := original_products x.val ω
  change a.x*(adjustedH V W/ω)=P.coeff 11/ω at p0
  change a.x*(adjustedJ W L/ω)=adjustedN V P/ω at n0
  have pp := reads.odd (i:=11) h.ne h.good.p (by decide)
  change reads A (P.coeff 11/ω) (p 11) at pp
  have pole : 1<A.valuation a.x := by
    by_contra! bound
    have u := reads.of_le bound
    have b : v 5≠0 := by
      intro e
      have l0 := ((upper_labels hc x ht h.ne scale).2 large).2
      change 3*v 5+2*w 1=0 at l0
      have r := (h.tiny_direction m).2.1
      change directionL v w=3*red A (z*a.r/ω) at r
      unfold directionL at r
      apply ny
      linear_combination (4*e-l0-r)/3
    have pe : p 11=0 := by
      have i := (u.mul h.h_read).2
      change red A (a.x*(adjustedH V W/ω))=red A a.x*directionH v w at i
      rw [p0,pp.2,d,mul_zero] at i
      exact i
    have je := jp.trans pe
    have j := (u.mul h.j_read).2
    change red A (a.x*(adjustedJ W L/ω))=red A a.x*directionJ w l at j
    have n : red A (adjustedN V P/ω)=directionN v p := h.n_read.2
    rw [n0,n,je,mul_zero,directionN,pe,mul_zero,zero_sub,neg_eq_zero] at j
    exact early_exclusion hc x large h b f je pe j (Or.inl k)
  have je : directionJ w l=0 := by
    by_contra ne
    have j := val_unit h.j_read ne
    have n : A.valuation (adjustedN V P/ω)≤1 := h.n_read.1
    change A.valuation (adjustedJ W L/ω)=1 at j
    rw [←n0,map_mul,j,mul_one] at n
    exact pole.not_ge n
  have pe := jp.symm.trans je
  obtain ⟨cb,sb⟩ := h.vertical_bounds ny
  refine ⟨pole,f,je,pe,cb,sb,h.vertical_ninth m ex ny,?_⟩
  have r := h.vertical_eleven ex ny
  change 2*red A a.s*red A (z*a.r/ω)=red A (z*a.c)*p 11-directionN v p at r
  rwa [pe,mul_zero,zero_sub] at r

#print axioms vertical_actual
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail

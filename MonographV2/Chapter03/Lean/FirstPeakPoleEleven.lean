import FirstPeakPoleResidual
import FirstPeakPoleProduct
import FirstPeakPoleNine
import FirstPeakAxes

/-! The ninth-axis numerator controls the product c x. This proves c P₁₁ vanishes before the eleventh equation is reduced. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000

open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Model
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {Y : K[X]} {w : RowInput K} (h : Model A.valuation Y w)
    (hc : CenteredAtZero A.valuation) (ht : A.valuation w.t≤1)
    (hs : A.valuation w.s≤1) (hr : A.valuation w.r≤1) (hz : 1<A.valuation w.c)
include h hc ht hs hr hz

theorem corner_zero (hj : A.valuation (Constant.J Y w)=1)
    (hh : A.valuation (hOf Y (sectionT Y w))<1) (hs' : A.valuation w.s<1) :
    A.valuation ((Y%ₘsectionT Y w).coeff 11)<1 := by
  let v := A.valuation
  let T := sectionT Y w
  let V := vOf Y T
  let W := wOf Y T
  let P := pOf Y T
  have ok : SectionOK Y w T := sectionT_ok h.center w
  have hn := h.product_N hc ht hs hr
  have n : v (Constant.N Y w)<1 := by
    rw [map_mul] at hn
    by_contra! b
    exact (not_lt_of_ge hn) (hz.trans_le (le_mul_of_one_le_right zero_le b))
  have e : w.x*Constant.J Y w=Constant.N Y w :=
    sub_eq_zero.mp ((Constant.seventh_identity h.center w).symm.trans (congrFun h.solve 0))
  have cx : v (w.c*w.x)≤1 := by
    rw [←e,←mul_assoc,map_mul,hj,mul_one] at hn
    exact hn
  have cp : v (w.c*P.coeff 11)<1 := by
    rw [show P.coeff 11=w.x*hOf Y T from ok.P11,←mul_assoc,map_mul]
    exact (mul_le_of_le_one_left zero_le cx).trans_lt hh
  have h9 : P.coeff 9=V.coeff 6*P.coeff 11 := by
    rw [show P.coeff 9=_ from ok.P9,show P.coeff 11=_ from ok.P11,mul_assoc]
  have z := (SecondPole.three_low_slots h.center ok.cent ok.L7 ok.P10 h9 w.t w.c w.s w.r).1
  have a : 0=(Y%ₘT).coeff 11-w.t*(P.coeff 7-P.coeff 11*V.coeff 4)+
      w.s*P.coeff 11*W.coeff 2-w.c*P.coeff 11+2*w.s*w.r :=
    (h.high_zero 11 (by decide)).symm.trans z
  have n' : v (w.t*(V.coeff 4*P.coeff 11-P.coeff 7))<1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le ht).trans_lt n
  have k : v (w.s*P.coeff 11*W.coeff 2)<1 :=
    Six.small_times v (Six.small_times v hs' (h.p11 hc)) ((h.all_integral hc).2.2.1 2)
  have two : v 2=1 := by simpa using hc.integer_unit 2 (by decide)
  have r : v (2*w.s*w.r)<1 := by
    rw [map_mul,map_mul,two,one_mul]
    exact (mul_le_of_le_one_right zero_le hr).trans_lt hs'
  have id : (Y%ₘT).coeff 11=w.c*P.coeff 11-
      (w.t*(V.coeff 4*P.coeff 11-P.coeff 7)+w.s*P.coeff 11*W.coeff 2+2*w.s*w.r) := by
    linear_combination -a
  rw [id]
  exact v.map_sub_lt cp (v.map_add_lt (v.map_add_lt n' k) r)

omit hs hr hz in
theorem ninth_constant (ha : A.valuation w.a<1) (hb : w.b=1) : A.valuation w.c≤1 := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  obtain ⟨s,r,_⟩ := h.ninth_quotient hc ha hb ht
  by_contra! z
  let u := shadow A w w.t 0 w.s w.r
  have a : u.a=0 := (red_vanish h.a).mpr ha
  have b : u.b=1 := by change red A w.b=1;rw [hb,red_one]
  have rows' : PoleRows u := h.pole_rows hc ht s r z
  have s' : A.valuation w.s<1 := (red_vanish s).mp rows'.1
  obtain ⟨o,j,k⟩ := h.read_ninth hc ha hb (h.slope_p hc ht s r z)
  have x := h.corner_zero hc ht s r z (unit_read j (by norm_num)) ((red_vanish k.1).mp k.2) s'
  exact Head.ninth_no_corner u a b rows' (o.2.symm.trans ((red_vanish o.1).mpr x))

#print axioms corner_zero
#print axioms ninth_constant
end Model
end
end MultiplicationBudget.BReflection.GeometricMass.Peak

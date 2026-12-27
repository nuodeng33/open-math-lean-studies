import FirstPeakGrowth
import FirstPeakWide
import SecondPoleLinkPeakTenRows
import SecondPoleLinkPeakTenTransport
import SecondPoleLinkPeakExtraEightGrowth
import SecondPoleLinkShiftCenter

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
open MultiplicationBudget.StagesB MF25.ReflectionSixthPacket MF25.ReflectionSixthPacket.Dilation
open MultiplicationBudget.BReflection.GeometricMass
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 26000
open MF25.ReflectionSixthPacket.Source
open IsLocalRing MultiplicationBudget.BReflection.GeometricMass.Peak
open MultiplicationBudget.BReflection.GeometricMass.Peak.Direction
open MultiplicationBudget.BReflection.GeometricMass.Tail
local instance insidePeakTenBig1 (T : Type) [CommRing T] [Algebra ℚ T] :
    Algebra ℚ (DualNumber T) := secondDualRatAlgebra T

variable {K : Type} [Field K] [CharZero K]
    {A : ValuationSubring K} {y : Fin 31→DualNumber K}
    {w : RowInput (DualNumber K)} {o : K}

theorem PeakData.ten_label_lift (h : PeakData A.valuation y w) :
    ∃ t : Fin 31→A, A.subtype ∘ t=peakJetLabels y 1 ∧
      IsLocalRing.residue A ∘ t=Direction.single (red A (y 29).snd) := by
  obtain ⟨hb,hy⟩ := h.ten_labels (o:=1) (map_one A.valuation).ge
  refine ⟨fun j=>liftTo A _ (hb j),rfl,?_⟩
  rw [div_one] at hy
  rw [←hy]
  exact funext fun j=>(red_of (liftTo A _ (hb j))).symm

#print axioms PeakData.ten_label_lift

theorem ten_big_even [Algebra PencilField K] [CharZero (ResidueField A)]
    {Y : K[X]} {w : RowInput K} (h : Peak.Model A.valuation Y w)
    (hc : CenteredAtZero A.valuation) (big : 1<A.valuation w.s)
    (large : A.valuation w.t<A.valuation w.s) (rr : A.valuation w.r≤A.valuation w.s) :
    A.valuation w.c≤A.valuation w.s ∧ A.valuation w.t^2≤A.valuation w.s := by
  let v := A.valuation
  let z := w.s⁻¹
  let d := Wide.originalDiv Y w
  have m := Wide.lens_of big large.le le_rfl rr
  have sp : 0<v w.s := zero_lt_one.trans big
  have ss : z*w.s=1 := inv_mul_cancel₀ (v.pos_iff.mp sp)
  have us : v (z*w.s)=1 := by rw [ss,map_one]
  have ts : v (z*w.t)<1 := by
    rw [map_mul,show z=w.s⁻¹ from rfl,map_inv₀,inv_mul_lt_iff₀ sp,mul_one]
    exact large
  obtain ⟨c,_⟩ := Wide.abrupt_limits h hc m ts (Or.inl us)
  obtain ⟨k,ek,rk⟩ := Wide.divide_row h hc m c 6 (by decide)
  have hv : Centered d.V 8 := v_top h.center (section_center Y w)
  have hw : Centered d.W 4 := w_top h.center (section_center Y w)
  have e6 := (Wide.cube_slots hv hw (z*w.t) (z*w.s) (z*w.r)).2.1
  rw [e6,ss] at ek
  have key : (z*w.t^2)*(3*1-z*w.t*(d.V.coeff 6-2*d.W.coeff 2))=k := by
    apply mul_left_cancel₀ m.nz
    rw [←ek]
    ring
  obtain ⟨_,a,b,_⟩ := h.all_integral hc
  have two : v 2=1 := by simpa using hc.integer_unit 2 (by decide)
  have three : v 3=1 := by simpa using hc.integer_unit 3 (by decide)
  have base : v (d.V.coeff 6-2*d.W.coeff 2)≤1 :=
    v.map_sub_le (a 6) (by rw [map_mul,two,one_mul];exact b 2)
  have tiny : v (z*w.t*(d.V.coeff 6-2*d.W.coeff 2))<1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le base).trans_lt ts
  have unit : v (3*1-z*w.t*(d.V.coeff 6-2*d.W.coeff 2))=1 := by
    rw [mul_one]
    apply (v.map_sub_le three.le tiny.le).eq_of_not_lt
    intro e
    have f := v.map_add_lt e tiny
    rw [sub_add_cancel,three] at f
    exact lt_irrefl _ f
  have q : v (z*w.t^2)≤1 := by
    have p := rk.1
    rw [←key,map_mul,unit,mul_one] at p
    exact p
  have den {x : K} (e : v (z*x)≤1) : v x≤v w.s := by
    rwa [map_mul,show z=w.s⁻¹ from rfl,map_inv₀,inv_mul_le_iff₀ sp,mul_one] at e
  exact ⟨den c,by rw [←map_pow];exact den q⟩

theorem PeakData.ten_even [Algebra PencilField K] (h : PeakData A.valuation y w)
    (hc : CenteredAtZero A.valuation) (big : 1<A.valuation w.s.fst)
    (large : A.valuation w.t.fst<A.valuation w.s.fst) :
    A.valuation w.c.fst≤A.valuation w.s.fst ∧ A.valuation w.t.fst^2≤A.valuation w.s.fst := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  apply ten_big_even h.even hc big large
  change A.valuation w.r.fst≤A.valuation w.s.fst
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hr⟩ := h.pure
  rw [hr,map_zero]
  exact zero_le

#print axioms ten_big_even
#print axioms PeakData.ten_even
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
open MultiplicationBudget.StagesB MF25.ReflectionSixthPacket MF25.ReflectionSixthPacket.Dilation
open MultiplicationBudget.BReflection.GeometricMass
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 26000
open MF25.ReflectionSixthPacket.Source
open IsLocalRing MultiplicationBudget.BReflection.GeometricMass.Peak
open MultiplicationBudget.BReflection.GeometricMass.Peak.Direction
open MultiplicationBudget.BReflection.GeometricMass.Tail
local instance insidePeakEightBig1 (T : Type) [CommRing T] [Algebra ℚ T] :
    Algebra ℚ (DualNumber T) := secondDualRatAlgebra T

variable {K : Type} [Field K] [CharZero K]
    {A : ValuationSubring K} {y : Fin 31→DualNumber K}
    {w : RowInput (DualNumber K)} {o : K}
variable [Algebra PencilField K]

theorem peak_big_less [CharZero (ResidueField A)]
    {Y : K[X]} {w : RowInput K} (h : Peak.Model A.valuation Y w)
    (hc : CenteredAtZero A.valuation) (a : A.valuation w.a<1)
    (big : 1<A.valuation w.s) (large : A.valuation w.t<A.valuation w.s)
    (rr : A.valuation w.r≤A.valuation w.s) :
    A.valuation w.c<A.valuation w.s := by
  let z := w.s⁻¹
  let d := Wide.originalDiv Y w
  have m := Wide.lens_of big large.le le_rfl rr
  have sn := A.valuation.pos_iff.mp (zero_lt_one.trans big)
  have ss : z*w.s=1 := inv_mul_cancel₀ sn
  have us : A.valuation (z*w.s)=1 := by rw [ss,map_one]
  have ts : A.valuation (z*w.t)<1 := by
    rw [map_mul,show z=w.s⁻¹ from rfl,map_inv₀,inv_mul_lt_iff₀
      (A.valuation.pos_iff.mpr sn),mul_one]
    exact large
  obtain ⟨c,_,r,_⟩ := Wide.abrupt_limits h hc m ts (.inl us)
  have u := Wide.upper h hc m
  have y := (h.all_integral hc).2.1 6
  have j := (Wide.low_constant m u y (h.p11 hc) c).1
  have ks : A.valuation (d.W.coeff 2)<1 := by
    have k : d.W.coeff 2=3*w.a-Y.coeff 30 := (actual_second_H_constant h.center w).2.2.1
    rw [k]
    apply A.valuation.map_sub_lt _ (h.small 30)
    have three : A.valuation 3=1 := by simpa using hc.integer_unit 3 (by decide)
    rw [map_mul,three,one_mul]
    exact a
  change A.valuation ((wOf Y (sectionT Y w)).coeff 2)<1 at ks
  have cs : red A (w.s⁻¹*w.c)=0 := by
    rw [ss,red_one,r,(red_vanish m.t).mpr ts,(red_vanish ks.le).mpr ks] at j
    linear_combination j/2
  have eq := (red_vanish c).mp cs
  rwa [map_mul,map_inv₀,inv_mul_lt_iff₀
    (A.valuation.pos_iff.mpr sn),mul_one] at eq

theorem PeakData.octic_six (h : PeakData A.valuation y w) (hc : CenteredAtZero A.valuation) :
    Ten.Row A.valuation w.t.fst w.c.fst w.s.fst 0 w.f.fst w.s.fst := by
  let Y := NormalB.target y
  let F := peakShift Y w 6
  let v := A.valuation
  obtain ⟨o,l,k,n,e,u,_,x,_,_⟩ := h.ten_shift hc 6 (by decide)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hr⟩ := h.pure
  have hf : F.row w.t w.c w.s w.r w.f w.s=0 := by
    rw [←(sectionT_ok (NormalB.target_top y) w).L6]
    exact h.raw_form 6 (by decide)
  have eq := shift_even_read F w.t w.c w.s w.r w.f hr hf
  have h2 : v 2=1 := by simpa using hc.integer_unit 2 (by decide)
  have he : v (-(2*w.f.fst))≤1 := by rw [v.map_neg,map_mul,h2,one_mul];exact h.f
  have z : v 0≤1 := by rw [map_zero];exact zero_le
  refine ⟨F.O.fst,F.L.fst,F.D.fst,F.N.fst,F.Cc.fst,-(2*w.f.fst),F.U.fst,0,
    F.Xs.fst,0,0,0,o.2,l.2,k.2,n.2,e.2,he,u.2,z,x.2,z,z,z,?_⟩
  dsimp only at eq
  linear_combination eq

/-- A displacement larger than both t and 1 forces four strict estimates.
No size condition on the pre-normalization odd column is used. -/
theorem PeakData.octic_big (h : PeakData A.valuation y w) (hc : CenteredAtZero A.valuation)
    (ha : A.valuation w.a.fst<1) (hf : A.valuation w.f.fst<1)
    (big : 1<A.valuation w.s.fst) (lt : A.valuation w.t.fst<A.valuation w.s.fst) :
    let v := A.valuation
    let W := secW (NormalB.target y) w
    v w.c.fst<v w.s.fst ∧ v w.t.fst^2<v w.s.fst ∧ v w.r.snd<1 ∧
      v (W.coeff 1).snd<1 ∧ v w.g.snd<1 ∧ v w.t.fst*v w.g.snd<1 := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  let v := A.valuation
  have three : v 3=1 := by simpa using hc.integer_unit 3 (by decide)
  have r : v w.r.fst≤v w.s.fst := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,e⟩ := h.pure
    rw [e,map_zero];exact zero_le
  have c := peak_big_less h.even hc ha big lt r
  have sq := (h.octic_six hc).tiny_square big lt (h.ten_even hc big lt).2 c.le hf three
  have p := h.ten_pair hc
  have hr := p.tiny_shift big lt c.le (h.entry_small hc ha)
  have j := (p.large big lt.le sq.le c.le).2
  have row := h.ten_five hc
  have g := row.large three big lt sq.le c.le hr.le (hr.trans big)
  exact ⟨c,sq,hr,j,g,row.tiny_product big lt sq c.le hr.le g three⟩

#print axioms peak_big_less
#print axioms PeakData.octic_six
#print axioms PeakData.octic_big
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
open MultiplicationBudget.StagesB MF25.ReflectionSixthPacket MF25.ReflectionSixthPacket.Dilation
open MultiplicationBudget.BReflection.GeometricMass
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 26000
open MF25.ReflectionSixthPacket.Source
open IsLocalRing MultiplicationBudget.BReflection.GeometricMass.Peak
open MultiplicationBudget.BReflection.GeometricMass.Peak.Direction
open MultiplicationBudget.BReflection.GeometricMass.Tail
local instance insidePeakEightSeven1 (T : Type) [CommRing T] [Algebra ℚ T] :
    Algebra ℚ (DualNumber T) := secondDualRatAlgebra T

variable {K : Type} [Field K] [CharZero K]
    {A : ValuationSubring K} {y : Fin 31→DualNumber K}
    {w : RowInput (DualNumber K)} {o : K}
variable [Algebra PencilField K]

/-- An oversized quadratic displacement makes the fifth projection
zero after reduction. No fourth root of a residue label occurs here. -/
theorem PeakData.octic_seven (h : PeakData A.valuation y w) (hc : CenteredAtZero A.valuation)
    (ha : A.valuation w.a.fst<1) (hf : A.valuation w.f.fst<1)
    (big : 1<A.valuation w.s.fst) (lt : A.valuation w.t.fst<A.valuation w.s.fst) :
    let v := A.valuation
    let Y := NormalB.target y
    let T := sectionT Y w
    let P := pOf Y T
    let V := vOf Y T
    v (P.coeff 5-P.coeff 8*V.coeff 5).snd<1 := by
  let v := A.valuation
  let Y := NormalB.target y
  let T := sectionT Y w
  let P := pOf Y T
  let V := vOf Y T
  let L := lOf Y T
  let F := peakShift Y w 7
  have hy : Centered Y 32 := NormalB.target_top _
  have ht : SectionOK Y w T := sectionT_ok hy w
  have two : v 2=1 := by simpa using hc.integer_unit 2 (by decide)
  obtain ⟨c,sq,r,_,_,tg⟩ := h.octic_big hc ha hf big lt
  obtain ⟨hO,hL,hD,_,hC,_,hV,_,hX,hZ⟩ := h.ten_shift hc 7 (by decide)
  obtain ⟨hN,hXs,hU⟩ := shift_seven_coeff (T:=T) (P:=P) (L:=L) (O:=Y%ₘT)
    (v_top hy ht.cent) (w_top hy ht.cent)
  obtain ⟨_,_,_,_,_,_,t',_,c',s',r'⟩ := h.pure
  have h7 : F.row w.t w.c w.s w.r 0 0=0 := by
    have u : F.row w.t w.c w.s w.r (L.coeff 7) 0=0 := h.raw_form 7 (by decide)
    rwa [show L.coeff 7=0 from ht.L7] at u
  have row := shift_seven_read F w.t w.c w.s w.r t' c' s' r' hN h7
  have hx : v (w.t.fst*F.Xs.snd)<1 := by
    have he : F.Xs= -2*w.g := by
      have h : F.Xs= -2*L.coeff 5 := hXs
      rwa [show L.coeff 5=w.g from ht.L5] at h
    rw [he,neg_mul,TrivSqZeroExt.snd_neg]
    change v (w.t.fst* -(2*w.g.snd+0*w.g.fst))<1
    rwa [zero_mul,add_zero,map_mul,v.map_neg,map_mul,two,one_mul]
  have u := shift_seven_small v w.t.fst w.c.fst w.s.fst w.r.snd F.O.snd F.L.snd
    F.D.snd F.Cc.snd F.U.snd F.V.fst F.Xs.snd F.Xr.fst F.Z.fst big lt sq c r
    (hO.2.trans (one_mul _).le) (hL.2.trans (one_mul _).le) (hD.2.trans (one_mul _).le)
    (hC.2.trans (one_mul _).le) hV.2 hx hX.2 hZ.2 row
  obtain ⟨t,_,z,p,_⟩ := h.ten_grade hc
  have he := shift_seven_extract F.U (P.coeff 5) (P.coeff 8) (P.coeff 11) (T.coeff 9)
    (T.coeff 6) (T.coeff 8) (V.coeff 5) (V.coeff 6) (P.coeff 7)
    (p 11).1 (t 9).1 (z 5).1 (z 6).1 hU
  have hz : v (V.coeff 6).fst<1 := by
    rw [(actual_second_H_constant hy w).1,show Y.coeff 30=y 30 from peak_target_coeff y 30]
    change v ((y 30).fst-2*w.a.fst)<1
    exact v.map_sub_lt (h.first 30) (by rwa [map_mul,two,one_mul])
  have ps : v (P.coeff 11).snd<1 := by
    rw [←peak_forced_entry hy]
    exact h.entry_small hc ha
  have small {x y : K} (a : v x<1) (b : v y≤1) : v (x*y)<1 :=
    (Ten.right (x:=x) le_rfl b).trans_lt a
  change v ((P.coeff 5).snd-((P.coeff 8).fst*(V.coeff 5).snd+(P.coeff 8).snd*(V.coeff 5).fst))<1
  rw [show (V.coeff 5).fst=0 from (z 5).1,mul_zero,add_zero,mul_comm,he]
  exact v.map_add_lt (v.map_add_lt (by rwa [v.map_neg]) (small ps (t 6).2))
    (small hz (v.map_sub_le ((p 7).2.trans (one_mul _).le) (small ps (t 8).2).le))

#print axioms PeakData.octic_seven
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

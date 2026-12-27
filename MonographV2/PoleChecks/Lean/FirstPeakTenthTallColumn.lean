import FirstPeakTenthFast
import FirstPeakCubic
import FirstPoleWideColumn

/-! Normalize the quotient equations by the polar quadratic and the true odd scale. A sixth unit keeps the independent constant column integral. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing PencilTwist
namespace Tenth
open MF25.ReflectionSixthPacket Source Direction Quartic
namespace Tall
set_option maxHeartbeats 7700000
set_option maxRecDepth 61000
variable {K : Type} [Field K] [CharZero K] {A : ValuationSubring K}
    {Y : K[X]} {w : RowInput K} {o : K}

def column (Y : K[X]) (w : RowInput K) (o : K) (j : ℕ) : CubicRow K :=
  let T := sectionT Y w
  let Q := Y/ₘT
  let V := vOf Y T
  let W := wOf Y T
  let U := wbar V W
  let L := lOf Y T
  let P := pOf Y T
  let c := o^(j%2)
  ⟨(shiftR0 Q V).coeff j/c,(shiftR1 Q V U).coeff j/c,(shiftR2 Q V U).coeff j/c,
    (shiftR3 Q V U).coeff j/c,(L.coeff j-if j=3 then P.coeff 11 else 0)/c,
    shiftLin w.s w.r U j/c/w.s⟩

theorem row (h : Model A.valuation Y w) (sn : w.s≠0) (j : ℕ) (hj : j=6 ∨ j=5 ∨ j=3) :
    (column Y w o j).equation w.x (w.x*w.s) w.u := by
  have e := cubic_row h.center w h.solve j hj
  dsimp only [column,CubicRow.equation,CubicRow.run]
  dsimp only at e
  rw [mul_assoc w.x w.s, mul_div_cancel₀ _ sn]
  linear_combination -(o^(j%2))⁻¹*e

variable [Algebra PencilField K]
    (m : Active A Y w o) (h : Model A.valuation Y w) (hc : CenteredAtZero A.valuation)
include m h hc

theorem integral (j : ℕ) (a : A.valuation (column Y w o j).z≤1)
    (b : A.valuation (column Y w o j).d≤1) : (column Y w o j).Integral A := by
  let g := parityGrade A.valuation (A.valuation o)
  have k := graded m h hc
  obtain ⟨r0,r1,r2,r3,_⟩ := graded_four g h.center (section_center _ _)
    (targetGood m h) k.t k.v0 k.w
  exact ⟨rescale_le m.nz (r0 j),rescale_le m.nz (r1 j),rescale_le m.nz (r2 j),
    rescale_le m.nz (r3 j),a,b⟩

variable (a : A.valuation w.a<1) (f : w.f=1)
    (pole : 1<A.valuation w.t) (fast : A.valuation w.t<A.valuation w.s)
include a pole fast

theorem column_data [CharZero (ResidueField A)] :
    let v := A.valuation
    let T := sectionT Y w
    let V := vOf Y T
    let W := wOf Y T
    let L := lOf Y T
    let P := pOf Y T
    let b := view A o V 5
    v w.r≤v o ∧ v (W.coeff 1)<v o ∧ v (L.coeff 5)<v o ∧
    v (L.coeff 3-P.coeff 11)<v o ∧ v (P.coeff 11)<v o ∧ b≠0 := by
  let v := A.valuation
  let T := sectionT Y w
  let V := vOf Y T
  let W := wOf Y T
  have fs : v w.t<size v w.s w.r := fast.trans_le (le_max_left _ _)
  obtain ⟨_,_,l,u,j⟩ := fast_slots m h hc pole fs
  obtain ⟨_,r,_,_,_⟩ := larger m h hc (by rw [max_eq_right pole.le];exact fs)
  obtain ⟨q,p,_⟩ := pivot m h hc
  refine ⟨r,l,u,j,(p a).1,?_⟩
  intro bad
  have coeff : v (V.coeff 5/o)<1 := by
    have y := reads.odd (i:=5) m.nz (graded m h hc).v0 (by decide)
    exact (red_vanish y.1).mp (y.2.trans bad)
  rw [map_div₀,div_lt_one₀ (v.pos_iff.mpr m.nz)] at coeff
  have y29 : Y.coeff 29=3*V.coeff 5+2*W.coeff 1 :=
    (top_three h.center (section_center Y w)).2.2.2.2.2
  have three : v 3=1 := by simpa using hc.integer_unit 3 (by decide)
  have two : v 2=1 := by simpa using hc.integer_unit 2 (by decide)
  have t : v (Y.coeff 29)<v o := by
    rw [y29]
    exact v.map_add_lt (by rw [map_mul,three,one_mul];exact coeff)
      (by rw [map_mul,two,one_mul];exact l)
  have s : v w.b<v o := by
    have eq : 3*w.b=Y.coeff 29+W.coeff 1 := by
      rw [show W.coeff 1=3*w.b-Y.coeff 29 from (actual_second_H_constant h.center w).2.2.2.1]
      ring
    have k := v.map_add_lt t l
    rwa [←eq,map_mul,three,one_mul] at k
  rw [(sectionT_ok h.center w).L5] at u
  exact q.le.not_gt (max_lt t (max_lt s u))

include f in
theorem pivot_column [CharZero (ResidueField A)] :
    let v := A.valuation
    let T := sectionT Y w
    let V := vOf Y T
    v w.x<1 ∧ view A o (shiftR0 (Y/ₘT) V) 5=0 := by
  let T := sectionT Y w
  let V := vOf Y T
  let W := wOf Y T
  let U := wbar V W
  let L := lOf Y T
  let P := pOf Y T
  let Q := Y/ₘT
  let v := A.valuation
  let B := view A o V 5
  have k := graded m h hc
  have ok : SectionOK Y w T := sectionT_ok h.center w
  obtain ⟨hr,wl,l5,l3,_,bn⟩ := column_data m h hc a pole fast
  have sp := zero_lt_one.trans (pole.trans fast)
  have sn : w.s≠0 := v.pos_iff.mp sp
  have small {u : K} (k : v u<v o) : reads A (u/o) 0 :=
    reads.of_lt (by rw [map_div₀,div_lt_one₀ (v.pos_iff.mpr m.nz)];exact k)
  have e6 : (column Y w o 6).d=1 := by
    change shiftLin w.s w.r U 6/o^0/w.s=1
    rw [shiftLin,ite_eq_left rfl,pow_zero,div_one,div_self sn]
  have e5 : reads A (column Y w o 5).d 0 := by
    change reads A (shiftLin w.s w.r U 5/o^1/w.s) 0
    rw [shiftLin,ite_eq_right (by decide),ite_eq_left rfl,pow_one]
    apply reads.of_lt
    rw [map_div₀,div_lt_one₀ sp]
    exact (show v (w.r/o)≤1 by rw [map_div₀,div_le_one₀ (v.pos_iff.mpr m.nz)];exact hr).trans_lt
      (pole.trans fast)
  have z6 : reads A (column Y w o 6).z 1 := by
    change reads A ((L.coeff 6-(if (6:ℕ)=3 then P.coeff 11 else 0))/o^0) 1
    rw [ite_eq_right (by decide),sub_zero,pow_zero,div_one,show L.coeff 6=1 from ok.L6.trans f]
    exact ⟨(map_one _).le,red_one _⟩
  have z5 : reads A (column Y w o 5).z 0 := by
    change reads A ((L.coeff 5-(if (5:ℕ)=3 then P.coeff 11 else 0))/o^1) 0
    rw [ite_eq_right (by decide),sub_zero,pow_one]
    exact small l5
  have z3 : reads A (column Y w o 3).z 0 := by
    change reads A ((L.coeff 3-(if (3:ℕ)=3 then P.coeff 11 else 0))/o^1) 0
    rw [ite_eq_left rfl,pow_one]
    exact small l3
  have bl : reads A (V.coeff 5/o) B := reads.odd m.nz k.v0 (by decide)
  obtain ⟨_,y5,_,u2,u1,_⟩ := top_three h.center ok.cent
  have y : reads A (column Y w o 5).e B := by
    change reads A ((shiftR3 Q V U).coeff 5/o^1) B
    change (shiftR3 Q V U).coeff 5=V.coeff 5-2*W.coeff 1 at y5
    rw [pow_one,y5,sub_div,mul_div_assoc]
    simpa only [mul_zero,sub_zero] using bl.sub (small wl).twice
  have e3 : reads A (column Y w o 3).d B := by
    have d1 : reads A (U.coeff 1/o) B := by
      change U.coeff 1=V.coeff 5-W.coeff 1 at u1
      rw [u1,sub_div]
      simpa only [sub_zero] using bl.sub (small wl)
    have d2 : v (U.coeff 2)≤1 := by
      change U.coeff 2=V.coeff 6-W.coeff 2 at u2
      rw [u2]
      exact v.map_sub_le (k.v0 6).1 (k.w 2).1
    change reads A (shiftLin w.s w.r U 3/o^1/w.s) B
    rw [shiftLin,ite_eq_right (by decide),ite_eq_right (by decide),pow_one,
      show (w.s*U.coeff 1+w.r*U.coeff 2)/o/w.s=
      U.coeff 1/o+w.r/o/w.s*U.coeff 2 by field_simp]
    have e5' : reads A (w.r/o/w.s) 0 := by
      change reads A (shiftLin w.s w.r U 5/o^1/w.s) 0 at e5
      rwa [shiftLin,ite_eq_right (by decide),ite_eq_left rfl,pow_one] at e5
    simpa only [zero_mul,add_zero] using d1.add (e5'.mul (reads.of_le d2))
  have i6 := integral m h hc 6 z6.1 (by rw [e6,map_one])
  have i5 := integral m h hc 5 z5.1 e5.1
  have i3 := integral m h hc 3 z3.1 e3.1
  obtain ⟨_,hx,_,q5⟩ := upper_regular (row h sn 6 (by decide)) (row h sn 5 (by decide))
    (row h sn 3 (by decide)) i6 i5 i3 (pole.trans fast) e6 e5.2 (e3.2.trans_ne bn)
    (z6.2.trans_ne one_ne_zero) z5.2 z3.2 (y.2.trans_ne bn)
  refine ⟨hx,?_⟩
  rw [view,layer_odd _ _ (by decide)]
  change red A ((shiftR0 Q V).coeff 5/o^1)=0 at q5
  rwa [pow_one] at q5

#print axioms column_data
#print axioms pivot_column
end Tall
end Tenth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak

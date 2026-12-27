import FirstPeakTenthTallColumn
import FirstPoleWideMixedA
import FirstPoleWideHigh

/-! The fifth and seventh projections rule out the fast quadratic branch on every scaled sixth unit, before any use of odd inertia. -/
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
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {Y : K[X]} {w : RowInput K} {o : K}
    (m : Active A Y w o) (h : Model A.valuation Y w) (hc : CenteredAtZero A.valuation)
    (a : A.valuation w.a<1) (f : w.f=1)
    (pole : 1<A.valuation w.t) (fast : A.valuation w.t<A.valuation w.s)
include m h hc a f pole fast
theorem zero_slots [CharZero (ResidueField A)] :
    let T := sectionT Y w
    let V := vOf Y T
    let P := pOf Y T
    view A o P 11=0 ∧ view A o P 7=0 ∧ view A o P 5=view A o P 8*view A o V 5 := by
  intro T V P
  let W := wOf Y T
  let L := lOf Y T
  let τ := o
  have hn : τ≠0 := m.nz
  have hy : Centered Y 32 := h.center
  have ok : SectionOK Y w T := sectionT_ok hy w
  obtain ⟨hx,h0⟩ := pivot_column m h hc a f pole fast
  have sc := graded m h hc
  obtain ⟨_,v,k,l,p,_⟩ := sc
  have tiny := reads.of_lt hx
  have r11 : reads A (P.coeff 11/τ) 0 := by
    rw [show P.coeff 11=w.x*hOf Y T from ok.P11,mul_div_assoc]
    simpa only [zero_mul] using tiny.mul (Tangent.theta_data hn v k)
  have a := high_eq_seven hy w
  have z : (secS Y w).coeff 7=0 := congrFun h.solve 0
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
    (((p 11).2 (by decide)).trans_lt m.small)).mul (reads.of_le (v 5).1))).mul v5))).2
  simp only [zero_mul,zero_add,sub_zero] at n
  change view A τ (shiftR0 (Y/ₘT) V) 5=0 at h0
  rw [view,layer_odd _ _ (by decide),q0,sub_div,add_div,
    show P.coeff 11*V.coeff 2/τ=P.coeff 11/τ*V.coeff 2 by ring,
    mul_div_assoc (P.coeff 8-P.coeff 11*V.coeff 5)] at h0
  exact sub_eq_zero.mp (n.symm.trans h0)

theorem impossible : False := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  let v := A.valuation
  let T := sectionT Y w
  let V := vOf Y T
  let W := wOf Y T
  let L := lOf Y T
  let P := pOf Y T
  let u := W.coeff 2/2
  have ok : SectionOK Y w T := sectionT_ok h.center w
  have hl : L.natDegree≤6 :=
    degree_drop_of_coeff (show L.natDegree ≤ 7 from Nat.le_of_lt_succ (l_bound h.center ok.cent))
      ok.L7 (by decide)
  have fs : v w.t<size v w.s w.r := fast.trans_le (le_max_left _ _)
  obtain ⟨bound,eq,_,_,_⟩ := fast_slots m h hc pole fs
  obtain ⟨hr,wl,l5,l3,p,bn⟩ := column_data m h hc a pole fast
  obtain ⟨_,p7,p5⟩ := zero_slots m h hc a f pole fast
  have j : v (L.coeff 3)<v o := by
    have t := v.map_add_lt l3 p
    rwa [sub_add_cancel] at t
  have h7 : v (P.coeff 7)<v o := by
    have r : reads A (P.coeff 7/o) 0 := by
      rw [←p7]
      exact reads.odd m.nz (graded m h hc).p (by decide)
    have t := (red_vanish r.1).mp r.2
    rwa [map_div₀,div_lt_one₀ (v.pos_iff.mpr m.nz)] at t
  have two : v 2=1 := by simpa using hc.integer_unit 2 (by decide)
  have tn : w.t≠0 := v.pos_iff.mp (zero_lt_one.trans pole)
  have sn : w.s≠0 := v.pos_iff.mp (zero_lt_one.trans (pole.trans fast))
  have data := graded m h hc
  obtain ⟨_,_,c,d,_⟩ := (top h).sharp data (v.pos_iff.mpr m.nz) two pole fs
  have hh : v u≤1 := by rw [show u=W.coeff 2/2 from rfl,map_div₀,two,div_one];exact (data.w 2).1
  have hd : v (w.t⁻¹*(w.c-u*w.s))≤1 := by
    have hk : 2*u=W.coeff 2 := mul_div_cancel₀ _ two_ne_zero
    have small : v (w.c-u*w.s)≤v w.t := by
      have e : 2*(w.c-u*w.s)=2*w.c-W.coeff 2*w.s := by rw [mul_sub,←mul_assoc,hk]
      have bd : v (2*(w.c-u*w.s))≤v w.t := by rw [e];exact d
      rwa [map_mul,two,one_mul] at bd
    rw [map_mul]
    refine (mul_le_mul_of_nonneg_left small zero_le).trans ?_
    rw [←map_mul,inv_mul_cancel₀ tn,map_one]
  have z : v w.t⁻¹≤1 := by rw [map_inv₀];exact (inv_lt_one_of_one_lt₀ pole).le
  have r0 : v (w.t⁻¹*w.r)≤v o := by rw [map_mul];exact (mul_le_of_le_one_left zero_le z).trans hr
  have e : red A (L.coeff 6)= -3*red A (w.t^2/w.s) := by
    rw [show L.coeff 6=w.f from ok.L6];exact eq
  have kill : red A (L.coeff 6)=0 :=
    force_sixth data m.nz m.small two pole fast c hh (v_top h.center ok.cent)
      (w_top h.center ok.cent) hl bound e l5 j wl p h7 p5 bn (top h)
      (data.layers m.small.le z hd r0 hh).1 (fun i hi => fast_equation h tn sn i (.inl hi))
  rw [show L.coeff 6=1 from ok.L6.trans f,red_one] at kill
  exact one_ne_zero kill

omit fast in
theorem no_larger : size A.valuation w.s w.r≤A.valuation w.t := by
  by_contra! big
  obtain ⟨t,_,_,_,_⟩ := larger m h hc (by rw [max_eq_right pole.le];exact big)
  rw [max_eq_right pole.le] at t
  exact impossible m h hc a f pole t

#print axioms zero_slots
#print axioms impossible
#print axioms no_larger
end Tall
end Tenth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak

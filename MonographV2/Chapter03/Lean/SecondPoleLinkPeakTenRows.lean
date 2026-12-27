import SecondPoleLinkPeakTenHead
import SecondPoleLinkPeakScaledRows
import SecondOriginalGap
import SecondPoleLinkPeakExtraTenRows
import SecondPoleLinkShiftDual
import SecondPoleLinkShiftScales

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
local instance (T : Type) [CommRing T] [Algebra ℚ T] :
    Algebra ℚ (DualNumber T) := secondDualRatAlgebra T

variable {K : Type} [Field K] [CharZero K]
    {A : ValuationSubring K} {y : Fin 31→DualNumber K}
    {w : RowInput (DualNumber K)} {o : K}

/-- Use the two-row projection to control the prefix for arbitrary a,
including a tie with either of the other two even head terms. -/
theorem PeakData.ten_grade [Algebra PencilField K] (h : PeakData A.valuation y w)
    (hc : CenteredAtZero A.valuation) :
    let g := secondFiniteValGrade A.valuation 1 1 le_rfl
    let Y := NormalB.target y
    let T := sectionT Y w
    g.Good T ∧ g.Good (Y%ₘT) ∧ g.Good (vOf Y T) ∧ g.Good (pOf Y T) ∧
      g.Good (wOf Y T) ∧ g.Good (lOf Y T) := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  let v := A.valuation
  let g := secondFiniteValGrade v 1 1 le_rfl
  let Y := NormalB.target y
  let z : RowInput (DualNumber K) := {w with x:=0}
  let T := sectionT Y z
  have hy : Centered Y 32 := NormalB.target_top _
  have hY : g.Good Y := h.target_grade
  have hrat (r : ℚ) : g.pure 0 (algebraMap ℚ (DualNumber K) r) :=
    ⟨rfl,(Model.rat_grade (u:=1) hc r).1⟩
  obtain ⟨a,b,d,f,l,_⟩ := h.pure
  have hT : g.Good T := finite_high_section_zero_good g hrat hy hY z
    ⟨a,h.a⟩ ⟨b,h.b⟩ ⟨d,h.d⟩ ⟨f,h.f⟩ ⟨l,h.g⟩ rfl
  have he : g.pure 3 (w.x*hOf Y T) := by
    have eh : hOf Y T=hOf Y (sectionT Y w) := by
      unfold T
      rw [section_h hy,section_h hy]
      rfl
    rw [eh]
    exact ⟨h.entry_zero,(h.ten_param hc).trans (one_mul _).ge⟩
  have ht : g.Good (sectionT Y w) := by
    rw [actual_original_x_section hy w]
    exact g.good_sub hT (g.mono (g.mul (hrat (1/2)) he))
  have t := section_center Y w
  exact ⟨ht,(g.good_div_mod Y _ hY ht t.monic (by rw [t.degree])).2,
    finite_high_graded_div g hy t hY ht⟩

theorem PeakData.ten_shift [Algebra PencilField K] (h : PeakData A.valuation y w)
    (hc : CenteredAtZero A.valuation)
    (j : ℕ) (hj : j=3 ∨ j=5 ∨ j=6 ∨ j=7) :
    (peakShift (NormalB.target y) w j).good (secondFiniteValGrade A.valuation 1 1 le_rfl) j := by
  obtain ⟨ht,ho,hv,hp,hw,hl⟩ := h.ten_grade hc
  exact shift_form_good _ ht hv hw hp hl ho j hj

variable [Algebra PencilField K] (model : PeakData A.valuation y w)
    (center : CenteredAtZero A.valuation)
include model center

theorem PeakData.ten_slots :
    let v := A.valuation
    let Y := NormalB.target y
    let T := sectionT Y w
    let H₀ := finiteHighTriple Y w 0
    let V := vOf Y T
    let W := wOf Y T
    let P := pOf Y T
    let O := Y%ₘT
    let e := P.coeff 11
    let H := V.coeff 6*e
    let K' := P.coeff 7-e*T.coeff 8
    let L := V.coeff 5*P.coeff 8-P.coeff 5-W.coeff 2*P.coeff 7+
          e*(T.coeff 6-W.coeff 0*V.coeff 6-T.coeff 9*V.coeff 5)
    v (O.coeff 11).snd≤1 ∧ v (W.coeff 2).fst≤1 ∧
      v (O.coeff 9).snd≤1 ∧ v L.snd≤1 ∧ v K'.snd≤1 ∧
      v H.snd≤1 ∧ v (P.coeff 8).fst≤1 ∧ v (V.coeff 6).fst≤1 ∧
      0=(O.coeff 11).snd-w.t.fst*H₀.snd+
        w.s.fst*e.snd*(W.coeff 2).fst-w.c.fst*e.snd+2*w.s.fst*w.r.snd ∧
      2*w.c.fst*w.r.snd-w.t.fst^2*w.g.snd=w.c.fst*H.snd-(O.coeff 9).snd-w.t.fst*L.snd+w.s.fst*K'.snd+
        w.s.fst^2*(W.coeff 1).snd+w.r.snd*((P.coeff 8).fst-2*(V.coeff 6).fst*w.s.fst) := by
  let v := A.valuation
  let Y := NormalB.target y
  let H₀ := finiteHighTriple Y w 0
  let T := sectionT Y w
  let Z := sectionT Y {w with x:=0}
  let P := pOf Y T
  let V := vOf Y T
  let W := wOf Y T
  let O := Y%ₘT
  let e := P.coeff 11
  have hy : Centered Y 32 := NormalB.target_top _
  have ht : SectionOK Y w T := sectionT_ok hy _
  have h9 : P.coeff 9=V.coeff 6*P.coeff 11 := by
    change (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11
    rw [ht.P9,ht.P11,mul_assoc]
  obtain ⟨h,_,h₆,_⟩ := three_low_slots hy ht.cent ht.L7 ht.P10 h9 w.t w.c w.s w.r
  change (Y%ₘdFactor T W w.t w.c w.s w.r).coeff 11=O.coeff 11-
    w.t*(P.coeff 7-e*V.coeff 4)+w.s*e*W.coeff 2-w.c*e+2*w.s*w.r at h
  have h11 : (Y%ₘdFactor T W w.t w.c w.s w.r).coeff 11=0 :=
    peak_low_vanish hy model.solve 11 (Or.inr (Or.inr rfl))
  have h7 : P.coeff 7-e*V.coeff 4=H₀ := by
    obtain ⟨hh,hv,_,_,h7⟩ := zero_section_shifts hy w
    change hOf Y T=hOf Y Z at hh
    change V=vOf Y Z at hv
    change P.coeff 7=H₀+w.x*hOf Y Z*(vOf Y Z).coeff 4 at h7
    have he : e=w.x*hOf Y T := ht.P11
    rw [h7,he,hh,hv,add_sub_cancel_right]
  rw [h11,h7] at h
  obtain ⟨hTg,hO,hV,hP,hW,_⟩ := model.ten_grade center
  have he0 : e.fst=0 := (hP 11).1
  have hW' : v (W.coeff 2).fst≤1 := (hW 2).2
  obtain ⟨_,_,_,_,_,_,ht',_,hc,hs,_⟩ := model.pure
  let g := secondFiniteValGrade v 1 1 le_rfl
  let H := V.coeff 6*e
  let K' := P.coeff 7-e*T.coeff 8
  let L := V.coeff 5*P.coeff 8-P.coeff 5-W.coeff 2*P.coeff 7+
        e*(T.coeff 6-W.coeff 0*V.coeff 6-T.coeff 9*V.coeff 5)
  have hH : g.pure 1 H := g.period (by decide) (g.mul (hV 6) (hP 11))
  have hK : g.pure 3 K' := by
    have hK' : g.pure 7 (e*T.coeff 8) := g.period (by decide) (g.mul (hP 11) (hTg 8))
    unfold K'
    rw [sub_eq_add_neg]
    exact g.period (by decide) (g.add (hP 7) (g.neg hK'))
  have hL : g.pure 1 L := by
    have ht₀ : g.pure 6 (W.coeff 0*V.coeff 6) := g.mul (hW 0) (hV 6)
    have ht₁ : g.pure 6 (T.coeff 9*V.coeff 5) := g.period (by decide) (g.mul (hTg 9) (hV 5))
    have ht₂ : g.pure 1 (e*(T.coeff 6-W.coeff 0*V.coeff 6-T.coeff 9*V.coeff 5)) := by
      simp only [sub_eq_add_neg]
      exact g.period (by decide) (g.mul (hP 11) (g.add (g.add (hTg 6) (g.neg ht₀)) (g.neg ht₁)))
    have hv : g.pure 5 (V.coeff 5*P.coeff 8) := g.period (by decide) (g.mul (hV 5) (hP 8))
    have hw : g.pure 5 (W.coeff 2*P.coeff 7) := g.period (by decide) (g.mul (hW 2) (hP 7))
    unfold L
    refine g.add ?_ ht₂
    simp only [sub_eq_add_neg]
    exact g.period (by decide) (g.add (g.add hv (g.neg (hP 5))) (g.neg hw))
  have h₆' : 2*w.c.fst*w.r.snd-w.t.fst^2*w.g.snd=w.c.fst*H.snd-
      (O.coeff 9).snd-w.t.fst*L.snd+w.s.fst*K'.snd+w.s.fst^2*(W.coeff 1).snd+
      w.r.snd*((P.coeff 8).fst-2*(V.coeff 6).fst*w.s.fst) := by
    have h₉ : (Y%ₘdFactor T W w.t w.c w.s w.r).coeff 9=0 := peak_low_vanish hy model.solve 9 (Or.inl rfl)
    rw [h₉,ht.L5] at h₆
    change 0=O.coeff 9-w.t^2*w.g+w.c*(2*w.r-H)-W.coeff 1*w.s^2+
      2*V.coeff 6*w.s*w.r-w.s*K'-w.r*P.coeff 8+w.t*L+w.r*e*T.coeff 9 at h₆
    have hr : w.r.fst=0 := model.pure.2.2.2.2.2.2.2.2.2.2
    have h' := congrArg TrivSqZeroExt.snd h₆
    simp only [pow_two,TrivSqZeroExt.snd_zero,TrivSqZeroExt.snd_add,
      TrivSqZeroExt.snd_sub,TrivSqZeroExt.fst_sub,
      show ∀ u v : DualNumber K, (u*v).snd=u.fst*v.snd+u.snd*v.fst from fun _ _ => rfl,
      show ∀ u v : DualNumber K, (u*v).fst=u.fst*v.fst from fun _ _ => rfl,
      show (2:DualNumber K).fst=(2:K) from rfl,
      show (2:DualNumber K).snd=0 from rfl,
      hr,hs,hc,ht',he0] at h'
    linear_combination -h'
  refine ⟨?_,hW',(hO 9).2,hL.2,?_,hH.2,(hP 8).2,(hV 6).2,?_,h₆'⟩
  · simpa only [one_mul] using (show v (O.coeff 11).snd≤1*1 from (hO 11).2)
  · simpa only [one_mul] using (show v K'.snd≤1*1 from hK.2)
  change w.t.snd=0 at ht'
  change w.s.snd=0 at hs
  change w.c.snd=0 at hc
  have h' := congrArg TrivSqZeroExt.snd h
  change 0=(O.coeff 11).snd-w.t.fst*H₀.snd+
    w.s.fst*e.snd*(W.coeff 2).fst-w.c.fst*e.snd+2*w.s.fst*w.r.snd
  simp only [TrivSqZeroExt.snd_zero,TrivSqZeroExt.snd_add,TrivSqZeroExt.snd_sub,
    show ∀ u v : DualNumber K, (u*v).snd=u.fst*v.snd+u.snd*v.fst from fun _ _ => rfl,
    show ∀ u v : DualNumber K, (u*v).fst=u.fst*v.fst from fun _ _ => rfl,
    show (2:DualNumber K).fst=(2:K) from rfl,
    show (2:DualNumber K).snd=0 from rfl,he0,ht',hs,hc] at h'
  linear_combination h'


#print axioms PeakData.ten_grade
#print axioms PeakData.ten_shift
#print axioms PeakData.ten_slots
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
local instance (T : Type) [CommRing T] [Algebra ℚ T] :
    Algebra ℚ (DualNumber T) := secondDualRatAlgebra T

variable {K : Type} [Field K] [CharZero K]
    {A : ValuationSubring K} {y : Fin 31→DualNumber K}
    {w : RowInput (DualNumber K)} {o : K}
variable [Algebra PencilField K]

theorem PeakData.ten_pair (h : PeakData A.valuation y w) (hc : CenteredAtZero A.valuation) :
    Ten.Pair A.valuation w.t.fst w.c.fst w.s.fst w.r.snd (peakParam y w) w.g.snd
      ((secW (NormalB.target y) w).coeff 1).snd := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  let Y := NormalB.target y
  let T := sectionT Y w
  let V := vOf Y T
  let P := pOf Y T
  let v := A.valuation
  let g := secondFiniteValGrade v 1 1 le_rfl
  have hy : Centered Y 32 := NormalB.target_top _
  have hrat (r : ℚ) : g.pure 0 (algebraMap ℚ (DualNumber K) r) :=
    ⟨rfl,(Model.rat_grade (u:=1) hc r).1⟩
  obtain ⟨a,b,d,f,l,_⟩ := h.pure
  have hj := finiteHighTriple_good g hrat hy h.target_grade w
    ⟨a,h.a⟩ ⟨b,h.b⟩ ⟨d,h.d⟩ ⟨f,h.f⟩ ⟨l,h.g⟩ 0
  obtain ⟨_,_,_,hp,hw,_⟩ := h.ten_grade hc
  have h2 : v 2=1 := by simpa using hc.integer_unit 2 (by decide)
  obtain ⟨o,m,t,j,k,_,p,u,e₁,e₂⟩ := h.ten_slots hc
  have he : (P.coeff 11).snd=peakParam y w := congrArg TrivSqZeroExt.snd
    (peak_forced_entry hy w).symm
  refine ⟨h2,h.ten_param hc,h.g,(hw 1).2,?_,?_⟩
  · rw [←he]
    exact ⟨_,_,_,o,hj.2.trans (one_mul _).le,m,e₁⟩
  have z : (P.coeff 11).fst=0 := (hp 11).1
  have val : v (V.coeff 6*P.coeff 11).snd≤v (peakParam y w) := by
    change v ((V.coeff 6).fst*(P.coeff 11).snd+(V.coeff 6).snd*(P.coeff 11).fst)≤_
    rw [z,mul_zero,add_zero,he]
    exact Ten.left u le_rfl
  exact ⟨_,_,_,_,_,_,t,j,k,val,p,u,e₂⟩

theorem PeakData.ten_five (h : PeakData A.valuation y w) (hc : CenteredAtZero A.valuation) :
    Ten.Row A.valuation w.t.fst w.c.fst w.s.fst w.r.snd w.g.snd w.r.snd := by
  let Y := NormalB.target y
  let F := peakShift Y w 5
  let v := A.valuation
  obtain ⟨o,l,k,n,e,u,b,x,r,z⟩ := h.ten_shift hc 5 (by decide)
  obtain ⟨_,_,_,_,_,_,ht,_,hC,hs,hr⟩ := h.pure
  have hf : F.row w.t w.c w.s w.r w.g w.r=0 := by
    rw [←(sectionT_ok (NormalB.target_top y) w).L5]
    exact h.raw_form 5 (by decide)
  have eq := shift_odd_read F w.t w.c w.s w.r w.g ht hC hs hr hf
  have h2 : v 2=1 := by simpa using hc.integer_unit 2 (by decide)
  have he : v (-(2*w.g.snd))≤1 := by rw [v.map_neg,map_mul,h2,one_mul];exact h.g
  refine ⟨F.O.snd,F.L.snd,F.D.snd,F.N.snd,F.Cc.snd,-(2*w.g.snd),F.U.snd,F.V.fst,
    F.Xs.snd,F.Xr.fst,F.Z.fst,0,o.2,l.2,k.2,n.2,e.2,he,u.2.trans (one_mul _).le,
    b.2,x.2.trans (one_mul _).le,r.2,z.2,by rw [map_zero];exact zero_le,?_⟩
  dsimp only at eq
  linear_combination eq

theorem PeakData.ten_three (h : PeakData A.valuation y w) (hc : CenteredAtZero A.valuation) :
    let Y := NormalB.target y
    let T := sectionT Y w
    let W := wOf Y T
    let L := lOf Y T
    Ten.Row A.valuation w.t.fst w.c.fst w.s.fst w.r.snd
      ((L.coeff 3).snd-peakParam y w)
      ((W.coeff 1).snd*w.s.fst+(W.coeff 2).fst*w.r.snd) := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  let v := A.valuation
  let Y := NormalB.target y
  let T := sectionT Y w
  let V := vOf Y T
  let W := wOf Y T
  let P := pOf Y T
  let L := lOf Y T
  let F := peakShift Y w 3
  let e := P.coeff 11
  let δ := (L.coeff 3).snd-e.snd
  have hy : Centered Y 32 := NormalB.target_top _
  have hT : SectionOK Y w T := sectionT_ok hy w
  have h9 : P.coeff 9=V.coeff 6*P.coeff 11 := by
    change (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11
    rw [hT.P9,hT.P11,mul_assoc]
  obtain ⟨_,_,_,_,_,_,ht,_,hC,hs,hr⟩ := h.pure
  have sq : w.r^2=0 := by
    rw [pow_two]
    apply TrivSqZeroExt.ext
    · change w.r.fst*w.r.fst=0
      rw [hr,mul_zero]
    change w.r.fst*w.r.snd+w.r.snd*w.r.fst=0
    rw [hr,zero_mul,mul_zero,zero_add]
  have ze : cut V (Y%ₘdFactor T W w.t w.c w.s w.r) 3=0 := peak_projected h.solve 3 (by decide)
  have h10 : (Y%ₘdFactor T W w.t w.c w.s w.r).coeff 10=0 :=
    peak_low_vanish hy h.solve 10 (Or.inr (Or.inl rfl))
  have h9' : (Y%ₘdFactor T W w.t w.c w.s w.r).coeff 9=0 :=
    peak_low_vanish hy h.solve 9 (Or.inl rfl)
  have hF := shift_third_identity hy hT.cent hT.L7 hT.P10 h9 w.t w.c w.s w.r sq
  dsimp only at hF
  rw [ze,h9',h10,mul_zero,mul_zero,sub_zero,sub_zero] at hF
  have eq := disp_dual_third F w.t w.c w.s w.r (L.coeff 3-e) e
    (W.coeff 1) (W.coeff 2) ht hC hs hr hF
  have h2 : v 2=1 := by simpa using hc.integer_unit 2 (by decide)
  have h4 : v (-(4:K))≤1 := by
    rw [v.map_neg]
    exact le_of_eq (by simpa using hc.integer_unit 4 (by decide))
  have he : e.snd=peakParam y w := congrArg TrivSqZeroExt.snd (peak_forced_entry hy w).symm
  have be : v e.snd≤1 := he.symm ▸ h.ten_param hc
  obtain ⟨_,_,_,_,_,hL⟩ := h.ten_grade hc
  have bd : v δ≤1 := v.map_sub_le ((hL 3).2.trans (one_mul _).le) be
  have E : v (-2*δ-e.snd)≤1 := v.map_sub_le
    (by rw [map_mul,v.map_neg,h2,one_mul];exact bd) be
  obtain ⟨o,l,k,n,a,u,b,x,r,z⟩ := h.ten_shift hc 3 (by decide)
  dsimp only
  rw [←he]
  refine ⟨F.O.snd,F.L.snd,F.D.snd,F.N.snd,F.Cc.snd,-2*δ-e.snd,F.U.snd,F.V.fst,
    F.Xs.snd,F.Xr.fst,F.Z.fst,-4,o.2.trans (one_mul _).le,l.2.trans (one_mul _).le,
    k.2.trans (one_mul _).le,n.2.trans (one_mul _).le,a.2.trans (one_mul _).le,E,u.2,
    b.2,x.2,r.2,z.2,h4,?_⟩
  dsimp only at eq
  rw [TrivSqZeroExt.snd_sub,mul_zero,sub_zero] at eq
  exact eq

#print axioms PeakData.ten_pair
#print axioms PeakData.ten_five
#print axioms PeakData.ten_three
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

import SecondPoleLinkPeakLowerPair
import SecondPoleLinkPeakExtraEdge
import SecondPoleLinkPeakWideCritical

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


theorem second_fourth_exact :
    let Y := secondOriginalDualTarget
    let w := secondOriginalDualRow
    let T := sectionT Y w
    let z := secondOriginalEvenRow
    let e := secondUpperRaw.e
    ((Y%ₘT).coeff 11).snd-z.t*secondFiniteActualH0.snd+
      z.s*e*((wOf Y T).coeff 2).fst-z.c*e+2*z.s*secondOriginalOddRow.r=0 := by
  let Y := secondOriginalDualTarget
  let w := secondOriginalDualRow
  let T := sectionT Y w
  let P := pOf Y T
  let V := vOf Y T
  let W := wOf Y T
  let O := Y%ₘT
  let e := P.coeff 11
  have hy : Centered Y 32 := by
    rw [show Y=secondOriginalDualTarget from rfl,←secondOriginalDual_target_eq]
    exact AffineB.F_top _
  have ht : SectionOK Y w T := sectionT_ok hy _
  have h9 : P.coeff 9=V.coeff 6*P.coeff 11 := by
    change (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11
    rw [ht.P9,ht.P11,mul_assoc]
  obtain ⟨h,_⟩ := three_low_slots hy ht.cent ht.L7 ht.P10 h9 w.t w.c w.s w.r
  change (Y%ₘdFactor T W w.t w.c w.s w.r).coeff 11=O.coeff 11-
    w.t*(P.coeff 7-e*V.coeff 4)+w.s*e*W.coeff 2-w.c*e+2*w.s*w.r at h
  have h11 : (Y%ₘdFactor T W w.t w.c w.s w.r).coeff 11=0 :=
    second_actual_low_vanish 11 (Or.inr (Or.inr rfl))
  obtain ⟨_,hY,hT⟩ := second_upper_grade
  obtain ⟨hV,hP,hW,_⟩ := finite_high_graded_div (secondDualGrade (fractionSign P31)) hy ht.cent hY hT
  have h7 : P.coeff 7-e*V.coeff 4=secondFiniteActualH0 :=
    (second_dual_heads (hW 2).1 (hW 1).1 (hV 6).1 (hV 5).1).2.2.2.2.2.2.1
  have he0 : e.fst=0 := (hP 11).1
  obtain ⟨_,_,_,_,_,_,ht',_,hc,hs,_⟩ := second_original_colors
  rw [h11,h7] at h
  change w.t.snd=0 at ht'
  change w.s.snd=0 at hs
  change w.c.snd=0 at hc
  have h' := congrArg TrivSqZeroExt.snd h
  change (O.coeff 11).snd-w.t.fst*secondFiniteActualH0.snd+
    w.s.fst*e.snd*(W.coeff 2).fst-w.c.fst*e.snd+2*w.s.fst*w.r.snd=0
  simp only [TrivSqZeroExt.snd_zero,TrivSqZeroExt.snd_add,TrivSqZeroExt.snd_sub,
    show ∀ u v : DualNumber PencilSource, (u*v).snd=u.fst*v.snd+u.snd*v.fst from fun _ _ => rfl,
    show ∀ u v : DualNumber PencilSource, (u*v).fst=u.fst*v.fst from fun _ _ => rfl,
    show (2:DualNumber PencilSource).fst=(2:PencilSource) from rfl,
    show (2:DualNumber PencilSource).snd=0 from rfl,he0,ht',hs,hc] at h'
  linear_combination -h'


namespace SecondWide
variable {q : SecondActualPrime} (d : SecondWide q)
local notation "R" => secondDVR q
local notation "r" => IsLocalRing.residue R
local notation "i" => primeToField (secondIdeal q)

theorem row4 (h : d.Valid) (m : secondSixBand q) :
    -r (d.b 6)*r d.l/3-2*r d.p*r d.l*r (d.b 1)*r (d.a 1)/3+
      2*(r d.p)^2*r (d.b 2)*r (d.a 2)-
      (r d.p)^2*(r d.l)^2*(r (d.a 1))^3*r (d.b 3)/27=0 := by
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let v := secondV q
  let Y := secondOriginalDualTarget
  let T := sectionT Y secondOriginalDualRow
  let O := Y%ₘT
  let W := wOf Y T
  have vO := (d.remainders h m).1
  have hH := d.minor h
  have inp := d.inputs h m
  have hi := primeToField_injective (secondIdeal q)
  have hv : ∀ x, (∃ a, i a=x) ↔ v x≤1 := second_scalar_local_iff q
  change SixthMiddle v z.a z.d z.f z.t z.c z.s at m
  have tn := (_root_.map_ne_zero v).mp (zero_lt_one.trans m.pole).ne'
  have cn := (_root_.map_ne_zero v).mp ((zero_lt_one.trans m.pole).trans m.band.1).ne'
  obtain ⟨mn,an,bn,_,ep,eq,_,_,sm,_,_,_,af,_,_,ea,_,eb,_⟩ := h
  have w := (Front.edges sm af inp).1
  have ee : i (d.b 6)=d.μ*(3*secondUpperRaw.e)/d.A/d.B := by
    rw [←second_upper_eta]
    exact eb 6
  have k := Front.fourth v i hi hv d.μ d.A d.B z.t z.c z.f u.g z.s u.r secondUpperRaw.e
    (secondTrueY 29) (O.coeff 11).snd secondFiniteActualH0.snd (W.coeff 2).fst
    d.p d.l (d.a 1) (d.b 1) (d.a 2) (d.b 2) (d.b 6) (d.b 3)
    an bn tn cn mn ep eq (ea 1) (eb 1) (ea 2) (eb 2) ee (eb 3) second_fourth_exact vO hH w
  linear_combination k

#print axioms row4
end SecondWide
#print axioms second_fourth_exact

end
end MultiplicationBudget.BReflection.Semilinear


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Front
open Polynomial OrderedB BRowBridge Window
noncomputable section
set_option maxHeartbeats 3300000
set_option maxRecDepth 20000
variable {K : Type} [Field K]
open TrivSqZeroExt

theorem raw_pair {S : K≃+*K} {Y T : (DualNumber K)[X]}
    (hy : Centered (R:=DualNumber K) Y 32) {w : RowInput (DualNumber K)} (ht : SectionOK (R:=DualNumber K) Y w T)
    (hY : (secondDualGrade S).Good Y) (hT : (secondDualGrade S).Good T)
    (et : w.t.snd=0) (ec : w.c.snd=0) (es : w.s.snd=0) (er : w.r.fst=0)
    (h10 : (Y%ₘdFactor T (wOf Y T) w.t w.c w.s w.r).coeff 10=0)
    (h9 : (Y%ₘdFactor T (wOf Y T) w.t w.c w.s w.r).coeff 9=0) :
    let v := read (vOf Y T)
    let h := read (wOf Y T)
    let p := read (pOf Y T)
    let l := read (lOf Y T)
    let o := read (Y%ₘT)
    let t := w.t.fst
    let c := w.c.fst
    let s := w.s.fst
    let r := w.r.snd
    o 10-t^2*l 6+2*c*s-h 2*s^2-s*p 8-t*Upper.c0 v p=0 ∧
    o 9-t^2*l 5+c*(2*r-v 6*p 11)-h 1*s^2+2*v 6*s*r-
      s*(p 7-p 11*read T 8)-r*p 8+
      t*(v 5*p 8-p 5-h 2*p 7+p 11*(read T 6-h 0*v 6))=0 := by
  let V := vOf Y T
  let W := wOf Y T
  let P := pOf Y T
  let L := lOf Y T
  let O := Y%ₘT
  have h' : P.coeff 9=V.coeff 6*P.coeff 11 := by
    unfold P V
    rw [ht.P9,ht.P11,mul_assoc]
  obtain ⟨_,a,b,_⟩ := three_low_slots hy ht.cent ht.L7 ht.P10 h' w.t w.c w.s w.r
  rw [h10] at a
  rw [h9] at b
  obtain ⟨hv,hp,hw,_⟩ := finite_high_graded_div (secondDualGrade S) hy ht.cent hY hT
  have e0 : (P.coeff 11).fst=0 := (hp 11).1
  have e1 : (P.coeff 7).fst=0 := (hp 7).1
  have e2 : (V.coeff 5).fst=0 := (hv 5).1
  have e3 : (W.coeff 1).fst=0 := (hw 1).1
  have a' := congrArg TrivSqZeroExt.fst a
  have b' := congrArg TrivSqZeroExt.snd b
  change 0=(O.coeff 10-w.t^2*L.coeff 6+2*w.c*w.s+w.r^2-W.coeff 2*w.s^2-
    w.s*(P.coeff 8-T.coeff 9*P.coeff 11)+w.r*W.coeff 2*P.coeff 11+
    w.t*(V.coeff 6*P.coeff 8-P.coeff 6+P.coeff 11*(T.coeff 7-
      W.coeff 1*V.coeff 6-T.coeff 10*V.coeff 5))).fst at a'
  change 0=(O.coeff 9-w.t^2*L.coeff 5+w.c*(2*w.r-V.coeff 6*P.coeff 11)-W.coeff 1*w.s^2+
    2*V.coeff 6*w.s*w.r-w.s*(P.coeff 7-P.coeff 11*T.coeff 8)-w.r*P.coeff 8+
    w.t*(V.coeff 5*P.coeff 8-P.coeff 5-W.coeff 2*P.coeff 7+
      P.coeff 11*(T.coeff 6-W.coeff 0*V.coeff 6-T.coeff 9*V.coeff 5))+
      w.r*P.coeff 11*T.coeff 9).snd at b'
  simp only [fst_add,fst_sub,fst_mul,fst_pow,er,e0,show (2:DualNumber K).fst=(2:K) from rfl] at a'
  simp only [pow_two,snd_add,snd_sub,fst_add,fst_sub,
    show ∀ x y : DualNumber K, (x*y).snd=x.fst*y.snd+x.snd*y.fst from fun _ _ => rfl,
    fst_mul,show (2:DualNumber K).fst=(2:K) from rfl,show (2:DualNumber K).snd=0 from rfl,
    e0,e1,e2,e3,et,ec,es,er] at b'
  constructor
  · change (O.coeff 10).fst-w.t.fst^2*(L.coeff 6).fst+2*w.c.fst*w.s.fst-
      (W.coeff 2).fst*w.s.fst^2-w.s.fst*(P.coeff 8).fst-
      w.t.fst*(-(P.coeff 8).fst*(V.coeff 6).fst+(P.coeff 6).fst)=0
    linear_combination -a'
  change (O.coeff 9).snd-w.t.fst^2*(L.coeff 5).snd+w.c.fst*
    (2*w.r.snd-(V.coeff 6).fst*(P.coeff 11).snd)-(W.coeff 1).snd*w.s.fst^2+
    2*(V.coeff 6).fst*w.s.fst*w.r.snd-w.s.fst*((P.coeff 7).snd-
      (P.coeff 11).snd*(T.coeff 8).fst)-w.r.snd*(P.coeff 8).fst+
    w.t.fst*((V.coeff 5).snd*(P.coeff 8).fst-(P.coeff 5).snd-
      (W.coeff 2).fst*(P.coeff 7).snd+(P.coeff 11).snd*
      ((T.coeff 6).fst-(W.coeff 0).fst*(V.coeff 6).fst))=0
  linear_combination -b'

theorem clean_pair [CharZero K] {x : Upper.Raw K} {Y T V W P L O : ℕ→K}
    (k : Upper.Source x Y T V W P L) (t c s r H : K)
    (e : P 7-P 11*V 4=H)
    (even : O 10-t^2*L 6+2*c*s-W 2*s^2-s*P 8-t*Upper.c0 V P=0)
    (odd : O 9-t^2*L 5+c*(2*r-V 6*P 11)-W 1*s^2+2*V 6*s*r-
      s*(P 7-P 11*T 8)-r*P 8+
      t*(V 5*P 8-P 5-W 2*P 7+P 11*(T 6-W 0*V 6))=0) :
    O 10-t^2*x.f+2*c*s-W 2*s^2-s*P 8-t*Upper.c0 V P=0 ∧
    O 9-t^2*x.g+c*(2*r-V 6*x.e)-(3*x.b+x.y 29/8)*s^2+2*V 6*s*r-
      s*(H-x.e*(V 6*W 2+W 0))-r*P 8+t*(-Upper.d0 V P-W 2*H+x.e*x.f)=0 := by
  constructor
  · rwa [k.l6] at even
  rw [k.lo4,k.lo6,k.solveW3,k.l6,k.l7,k.p9] at odd
  rw [k.p9] at e
  unfold Upper.d0
  rw [k.p9]
  linear_combination odd+(s+t*W 2)*e

#print axioms raw_pair
#print axioms clean_pair
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Front


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Front
open Polynomial OrderedB BRowBridge Window
noncomputable section
set_option maxHeartbeats 3300000
set_option maxRecDepth 20000
variable {K : Type} [Field K]

section
variable {R : Type} [CommRing R] [Nontrivial R]

omit [Nontrivial R] in
theorem linear_seven {T V W P : R[X]} (hw : Centered W 4)
    (hp : P.natDegree≤11) (h4 : T.coeff 4=0) (s r : R) :
    let e := P.coeff 11
    let j := P.coeff 8-V.coeff 5*e
    (lowOne T V W P s r).coeff 7=
      -P.coeff 3-W.coeff 2*P.coeff 5-W.coeff 1*P.coeff 6-W.coeff 0*P.coeff 7+
      T.coeff 7*j+s*(-P.coeff 5+e*T.coeff 6)+r*(-P.coeff 6+e*T.coeff 7) := by
  let e := P.coeff 11
  let q := P.coeff 8-V.coeff 5*e+r*e
  have u : lowOne T V W P s r=
      0-W*P-C s*(X^2*P)-C r*(X*P)+C e*(X^3*T)+C (s*e)*(X*T)+C q*T := by
    unfold lowOne shiftPair auxQuot q e
    simp only [map_neg]
    ring
  dsimp only
  rw [u]
  simp only [coeff_add,coeff_sub,coeff_C_mul,coeff_X_pow_mul',coeff_X_mul,coeff_zero]
  rw [coeff_window hw.degree.le hp 7 (by decide)]
  change 0-(0+W.coeff 0*P.coeff 7+W.coeff 1*P.coeff 6+W.coeff 2*P.coeff 5+
    W.coeff 3*P.coeff 4+W.coeff 4*P.coeff 3)-s*P.coeff 5-r*P.coeff 6+
    e*T.coeff 4+s*e*T.coeff 6+q*T.coeff 7=_
  rw [h4,show W.coeff 3=0 from hw.prev (by decide),hw.top]
  unfold q e
  ring

theorem raw_seven {Y T : R[X]} {w : RowInput R} (hy : Centered Y 32)
    (ht : SectionOK Y w T) (t c s r u v : R) (hs : s=t*u) (hr : r=t*v) :
    let V := vOf Y T
    let W := wOf Y T
    let P := pOf Y T
    let L := lOf Y T
    let e := P.coeff 11
    let j := P.coeff 8-V.coeff 5*e
    let a := -P.coeff 3-W.coeff 2*P.coeff 5-W.coeff 1*P.coeff 6-W.coeff 0*P.coeff 7+
      T.coeff 7*j
    (Y%ₘdFactor T W t c s r).coeff 7=(Y%ₘT).coeff 7+t*a+
      t^2*(-L.coeff 3-W.coeff 1*L.coeff 6-W.coeff 2*L.coeff 5+e)-c*P.coeff 7+
      s*(-P.coeff 5+e*T.coeff 6)+r*(-P.coeff 6+e*T.coeff 7)-
      2*t*(s*L.coeff 5+r*L.coeff 6)+2*c*(s*V.coeff 5+r*V.coeff 6)+
      s^2*(V.coeff 3-T.coeff 7)+2*s*r*V.coeff 4+r^2*V.coeff 5 := by
  have p : (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11 := by
    rw [ht.P9,ht.P11,mul_assoc]
  have l := low_mixed_seven hy ht.cent ht.L7 ht.P10 p t c u v
  have k := linear_seven (V:=vOf Y T) (P:=pOf Y T) (w_top hy ht.cent)
    (Nat.le_of_lt_succ (p_bound ht.cent)) ht.z4 u v
  dsimp only at l k ⊢
  rw [hs,hr,l,k]
  ring

#print axioms linear_seven
#print axioms raw_seven
end

open TrivSqZeroExt in
theorem seven {S : K≃+*K} {Y T : (DualNumber K)[X]}
    (hy : Centered (R:=DualNumber K) Y 32) {w : RowInput (DualNumber K)} (ht : SectionOK (R:=DualNumber K) Y w T)
    (hY : (secondDualGrade S).Good Y) (hT : (secondDualGrade S).Good T)
    (et : w.t.snd=0) (ec : w.c.snd=0) (es : w.s.snd=0) (er : w.r.fst=0)
    (tn : w.t.fst≠0)
    (h7 : (Y%ₘdFactor T (wOf Y T) w.t w.c w.s w.r).coeff 7=0) :
    let v := read (vOf Y T)
    let h := read (wOf Y T)
    let p := read (pOf Y T)
    let l := read (lOf Y T)
    let o := read (Y%ₘT)
    let t := w.t.fst
    let c := w.c.fst
    let s := w.s.fst
    let r := w.r.snd
    let a := -p 3-h 2*p 5-h 1*p 6-h 0*p 7+read T 7*p 8
    o 7+t*a+t^2*(-l 3-h 1*l 6-h 2*l 5+p 11)-c*p 7+
      s*(-p 5+p 11*read T 6)-r*p 6-2*t*(s*l 5+r*l 6)+2*c*(s*v 5+r*v 6)+
      s^2*(v 3-read T 7)+2*s*r*v 4=0 := by
  let u : DualNumber K := ⟨w.s.fst/w.t.fst,0⟩
  let d : DualNumber K := ⟨0,w.r.snd/w.t.fst⟩
  have hs : w.s=w.t*u := by
    apply TrivSqZeroExt.ext
    · exact (mul_div_cancel₀ _ tn).symm
    change w.s.snd=w.t.fst*0+w.t.snd*(w.s.fst/w.t.fst)
    rw [es,et,mul_zero,zero_mul,add_zero]
  have hr : w.r=w.t*d := by
    apply TrivSqZeroExt.ext
    · exact er.trans (mul_zero _).symm
    change w.r.snd=w.t.fst*(w.r.snd/w.t.fst)+w.t.snd*0
    rw [mul_zero,add_zero,mul_div_cancel₀ _ tn]
  have a := raw_seven hy ht w.t w.c w.s w.r u d hs hr
  dsimp only at a
  rw [h7] at a
  have b := congrArg TrivSqZeroExt.snd a
  obtain ⟨hv,hp,hw,hl⟩ := finite_high_graded_div (secondDualGrade S) hy ht.cent hY hT
  simp only [pow_two,snd_zero,snd_sub,snd_add,snd_neg,fst_neg,fst_add,fst_sub,
      show ∀ x y : DualNumber K, (x*y).snd=x.fst*y.snd+x.snd*y.fst from fun _ _ => rfl,
      fst_mul,show (2:DualNumber K).fst=(2:K) from rfl,show (2:DualNumber K).snd=0 from rfl,
      (hp 11).1,(hp 7).1,(hp 5).1,(hw 1).1,(hv 5).1,(hT 7).1,(hl 5).1,et,ec,es,er] at b
  change ((Y%ₘT).coeff 7).snd+w.t.fst*(-((pOf Y T).coeff 3).snd-
    ((wOf Y T).coeff 2).fst*((pOf Y T).coeff 5).snd-
    ((wOf Y T).coeff 1).snd*((pOf Y T).coeff 6).fst-
    ((wOf Y T).coeff 0).fst*((pOf Y T).coeff 7).snd+
    (T.coeff 7).snd*((pOf Y T).coeff 8).fst)+
    w.t.fst^2*(-((lOf Y T).coeff 3).snd-((wOf Y T).coeff 1).snd*((lOf Y T).coeff 6).fst-
    ((wOf Y T).coeff 2).fst*((lOf Y T).coeff 5).snd+((pOf Y T).coeff 11).snd)-
    w.c.fst*((pOf Y T).coeff 7).snd+w.s.fst*(-((pOf Y T).coeff 5).snd+
    ((pOf Y T).coeff 11).snd*(T.coeff 6).fst)-w.r.snd*((pOf Y T).coeff 6).fst-
    2*w.t.fst*(w.s.fst*((lOf Y T).coeff 5).snd+w.r.snd*((lOf Y T).coeff 6).fst)+
    2*w.c.fst*(w.s.fst*((vOf Y T).coeff 5).snd+w.r.snd*((vOf Y T).coeff 6).fst)+
    w.s.fst^2*(((vOf Y T).coeff 3).snd-(T.coeff 7).snd)+
    2*w.s.fst*w.r.snd*((vOf Y T).coeff 4).fst=0
  linear_combination -b

#print axioms seven
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Front

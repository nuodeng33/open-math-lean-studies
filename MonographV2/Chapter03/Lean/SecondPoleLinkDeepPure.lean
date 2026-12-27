import SecondPoleLinkDeepScalar
import SecondPoleLinkDeepCut
import SecondPoleLinkFarInput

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
local instance : Algebra ℚ (DualNumber PencilSource) := secondDualRatAlgebra PencilSource


def deepCut (j : ℕ) :=
  let Y := secondOriginalDualTarget
  let T := sectionT Y secondOriginalDualRow
  cut (vOf Y T) (pOf Y T) j

theorem second_deep_pair_read (q : SecondActualPrime) (A B : PencilSource)
    (F : SecondFarFrame q A B)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (ht : 1<secondV q secondOriginalEvenRow.t)
    (hc : (secondV q secondOriginalEvenRow.t)^2<secondV q secondOriginalEvenRow.c)
    (j : ℕ) (hj : j=5 ∨ j=6) :
    let v := secondV q
    let z := secondOriginalEvenRow
    let u := secondOriginalOddRow
    let a := if j=6 then actualSecondShiftedA else secondFiniteShiftedB
    let b := if j=6 then z.s else u.r
    let f := if j=6 then z.f else u.g
    let D := if j=6 then A else B
    ∃ x₀ x₁ x₂ x₄ : PencilSource,
      v x₀≤v D ∧ v x₁≤v D ∧ v x₂≤v D ∧ v x₄≤v D ∧
      0=x₀+z.t*x₁+z.t^2*x₂-z.t^3*(8*a+3*(b/z.t))-
        z.c*pureRead j (deepCut j)-2*z.c*z.t*f+2*z.t^2*x₄ := by
  let v := secondV q
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let Y := secondOriginalDualTarget
  let w := secondOriginalDualRow
  let T := sectionT Y w
  let P := pOf Y T
  let V := vOf Y T
  let W := wOf Y T
  let L := lOf Y T
  let g := secondFiniteValGrade v (v A) (v B) F.small.le
  let π := z.t/z.c
  let σ := z.c/z.t^2
  have htp := zero_lt_one.trans ht
  have htc := (show v z.t<v z.t^2 by rw [pow_two];exact lt_mul_of_one_lt_left htp ht).trans hc
  have hcp := htp.trans htc
  have hc0 : z.c≠0 := (_root_.map_ne_zero v).mp hcp.ne'
  let p : DualNumber PencilSource := ⟨π,0⟩
  let x : DualNumber PencilSource := ⟨σ*z.s,0⟩
  let y : DualNumber PencilSource := ⟨0,σ*u.r⟩
  have hy : Centered Y 32 := by
    rw [show Y=secondOriginalDualTarget from rfl,←secondOriginalDual_target_eq]
    exact AffineB.F_top _
  have ht0 : z.t≠0 := (_root_.map_ne_zero v).mp (zero_lt_one.trans ht).ne'
  have hπ : π*σ=1/z.t := by unfold π σ;field_simp
  have hp : g.pure 0 p := ⟨rfl,by
    change v (z.t/z.c)≤1
    rw [map_div₀]
    exact (div_le_one₀ hcp).mpr htc.le⟩
  have hx : g.pure 2 x := ⟨rfl,F.scaledS⟩
  have hy' : g.pure 1 y := ⟨rfl,F.scaledR⟩
  obtain ⟨_,_,_,_,_,_,ht',_,hc',hs',hr'⟩ := second_original_colors
  have hcp' : w.c*p=w.t := by
    apply TrivSqZeroExt.ext
    · change z.c*(z.t/z.c)=z.t
      field_simp
    change w.c.fst*0+w.c.snd*π=w.t.snd
    rw [hc',ht',mul_zero,zero_mul,zero_add]
  have hs₀ : w.t*(p*x)=w.s := by
    apply TrivSqZeroExt.ext
    · change z.t*(π*(σ*z.s))=z.s
      rw [←mul_assoc π σ,hπ]
      field_simp
    change w.t.fst*(π*0+0*(σ*z.s))+w.t.snd*(π*(σ*z.s))=w.s.snd
    rw [ht',hs']
    ring
  have hr₀ : w.t*(p*y)=w.r := by
    apply TrivSqZeroExt.ext
    · change w.t.fst*(π*0)=w.r.fst
      rw [hr',mul_zero,mul_zero]
    change z.t*(π*(σ*u.r)+0*0)+w.t.snd*(π*0)=u.r
    rw [ht',zero_mul,zero_mul,add_zero,add_zero]
    rw [←mul_assoc π σ,hπ]
    field_simp
  have htT : SectionOK Y w T := sectionT_ok hy _
  have h₉ : P.coeff 9=V.coeff 6*P.coeff 11 := by
    change (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11
    rw [htT.P9,htT.P11,mul_assoc]
  have heq : cut V (Y%ₘdFactor T W w.t w.c (w.t*(p*x)) (w.t*(p*y))) j=0 := by
    rw [hs₀,hr₀]
    have h : (secRsub Y w).coeff j=0 := by
      rcases hj with rfl|rfl
      · exact congrFun secondOriginalDual_rows_zero (9:Fin 11)
      exact congrFun secondOriginalDual_rows_zero (8:Fin 11)
    rw [secRsub,coeff_sub,coeff_C_mul,finite_low_selected_C_coeff w j (by omega)] at h
    exact h
  have hA0 := (_root_.map_ne_zero v).mp F.pos.ne'
  have hB0 := (_root_.map_ne_zero v).mp (zero_lt_one.trans_le F.big).ne'
  obtain ⟨hT,hO,hV,hP,hW,hL⟩ := second_undisplaced_grade q A B hA0 hB0 F.small.le
    F.param F.big F.a F.b hd F.f F.g
  have hx' : g.pure 2 (p*x) := g.mul hp hx
  have hy'' : g.pure 1 (p*y) := g.mul hp hy'
  obtain ⟨h₁,h₂,_⟩ := pair_aux_grade g hT hV hW hP hL hx' hy''
  have h₃ := (pair_aux_grade g hT hV hW hP hL hx hy').2.2
  let a := cut V (Y%ₘT) j
  let b := cut V (lowOne T V W P (p*x) (p*y)) j
  let d := cut V (lowTwo T V W P L (p*x) (p*y)) j
  let e := cut V P j
  let k := cut V (shiftPair x y*V) j
  have he := low_pair_cut hy htT.cent htT.L7 htT.P10 h₉ w.t w.c (p*x) (p*y) j hj
  dsimp only at he
  rw [heq,cut_scaled_pair,show 2*w.c*w.t*(p*k)=2*w.t^2*k by
    linear_combination 2*w.t*k*hcp'] at he
  have bound (t : DualNumber PencilSource) (h : g.pure j t) :
      v (pureRead j t) ≤ v (if j=6 then A else B) := by
    rcases hj with rfl|rfl
    · exact h.2
    exact h.2
  refine ⟨pureRead j a,pureRead j b,pureRead j d,pureRead j k,bound _ (cut_good g hV hO j),
    bound _ (cut_good g hV h₁ j),bound _ (cut_good g hV h₂ j),bound _ (cut_good g hV h₃ j),?_⟩
  have hu := pureRead_scale j w.t w.c ht' hc' (W.coeff (j-4)) ((shiftPair (p*x) (p*y)).coeff (j-4))
    (V.coeff j) (L.coeff j) a b d e k he

  have hsf : pureRead j (L.coeff j)=(if j=6 then z.f else u.g) := by
    rcases hj with rfl|rfl
    · change (L.coeff 5).snd=u.g
      rw [show L.coeff 5=w.g from htT.L5]
      rfl
    change (L.coeff 6).fst=z.f
    rw [show L.coeff 6=w.f from htT.L6]
    rfl
  have hsx : pureRead j ((shiftPair (p*x) (p*y)).coeff (j-4))=
      (if j=6 then z.s else u.r)/z.t := by
    rcases hj with rfl|rfl
    · have hr1 : (shiftPair (p*x) (p*y)).coeff 1=p*y := by
        rw [shiftPair,coeff_add,coeff_C_mul,coeff_C_mul]
        norm_num [coeff_X_pow,coeff_X]
      change ((shiftPair (p*x) (p*y)).coeff 1).snd=u.r/z.t
      rw [hr1]
      change π*(σ*u.r)+0*0=u.r/z.t
      rw [mul_zero,add_zero]
      rw [←mul_assoc π σ,hπ]
      field_simp
    have hs2 : (shiftPair (p*x) (p*y)).coeff 2=p*x := by
      rw [shiftPair,coeff_add,coeff_C_mul,coeff_C_mul]
      norm_num [coeff_X_pow,coeff_X]
    change ((shiftPair (p*x) (p*y)).coeff 2).fst=z.s/z.t
    rw [hs2]
    change π*(σ*z.s)=z.s/z.t
    rw [←mul_assoc π σ,hπ]
    field_simp
  have hlead : 2*pureRead j (W.coeff (j-4))-pureRead j (V.coeff j)=
      8*(if j=6 then actualSecondShiftedA else secondFiniteShiftedB) := by
    obtain ⟨hA,hB,_⟩ := second_dual_heads (hW 2).1 (hW 1).1 (hV 6).1 (hV 5).1
    rcases hj with rfl|rfl
    · change 2*(W.coeff 1).snd-(V.coeff 5).snd=8*secondFiniteShiftedB
      change 2*(W.coeff 1).snd+0*(W.coeff 1).fst-(V.coeff 5).snd=8*secondFiniteShiftedB at hB
      rwa [zero_mul,add_zero] at hB
    exact hA
  have hcoef : 2*pureRead j (W.coeff (j-4))+
      3*((if j=6 then z.s else u.r)/z.t)-pureRead j (V.coeff j)=
      8*(if j=6 then actualSecondShiftedA else secondFiniteShiftedB)+
        3*((if j=6 then z.s else u.r)/z.t) := by linear_combination hlead
  rw [hsf,hsx,hcoef] at hu
  exact hu
#print axioms deepCut
#print axioms second_deep_pair_read

end
end MultiplicationBudget.BReflection.Semilinear


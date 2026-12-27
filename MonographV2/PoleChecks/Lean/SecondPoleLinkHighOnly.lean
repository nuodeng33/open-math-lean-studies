import SecondPoleLinkShiftRowSeven
import SecondPoleLinkShiftTEnd
import SecondPoleLinkJetEnd

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB MultiplicationBudget.StagesB
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 28000

variable {R : Type} [CommRing R]

theorem disp_u5 {T V W P L O : R[X]} (h4 : T.coeff 4=0) (hv : Centered V 8) :
    let F := shiftForm T V W P L O 5
    let I := dispIntercept V P
    let e := P.coeff 11
    F.U= -I 3+V.coeff 5*I 6+V.coeff 4*(P.coeff 7-e*T.coeff 8)-
      e*(T.coeff 7*V.coeff 5+(V.coeff 3-V.coeff 6*V.coeff 5)*T.coeff 9) := by
  have h7 : V.coeff 7=0 := hv.prev (by decide)
  change cut V (shiftColumn T P 1) 5+cut V (X^2*V) 5*(P.coeff 8-T.coeff 9*P.coeff 11)+
    cut V (X*V) 5*(P.coeff 7-P.coeff 11*T.coeff 8)=_
  norm_num [dispIntercept,shiftColumn,cut,coeff_add,coeff_sub,coeff_X_pow_mul',coeff_X_mul,
    coeff_C_mul,h4,h7]
  ring

theorem disp_xs5 (V W P L : R[X]) (q : R)
    (h : q= -2*(L.coeff 3-P.coeff 11)+2*V.coeff 5*L.coeff 6) :
    q= -tenJ W P L+3*P.coeff 11-2*W.coeff 1*L.coeff 6-2*W.coeff 2*L.coeff 5+
      2*V.coeff 5*L.coeff 6 := by
  rw [h,tenJ]
  ring

#print axioms disp_u5
#print axioms disp_xs5
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insideShiftEnd1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insideShiftEnd2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insideShiftEnd3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insideShiftEnd4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insideShiftEnd5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insideShiftEnd6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insideShiftEnd7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insideShiftEnd8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insideShiftEnd9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


theorem second_disp_intercept (j : ℕ) (hj : j≠8) :
    secondDispHigh j=dispIntercept dispBaseV dispBaseP j := by
  unfold secondDispHigh dispHighAt
  simp only [second_disp_section.2,ite_eq_right hj]
  rfl

theorem SecondShiftBand.five_coeff {q : SecondActualPrime} (w : SecondShiftBand q) :
    let P := dispBaseP
    let V := dispBaseV
    let W := dispBaseW
    let T := dispBaseT
    let F := secondShiftFormAt 5
    let I := secondDispHigh
    let e := (P.coeff 11).snd
    let f := secondOriginalEvenRow.f
    let g := secondOriginalOddRow.g
    F.U.snd= -(I 3).snd+(V.coeff 5).snd*(I 6).fst+
      (V.coeff 4).fst*((P.coeff 7).snd-e*(T.coeff 8).fst) ∧
    F.Xs.snd= -2*secondFiniteActualH1.snd+3*e-2*(W.coeff 1).snd*f-2*(W.coeff 2).fst*g+
      2*(V.coeff 5).snd*f := by
  let Y := secondOriginalDualTarget
  let T := dispBaseT
  let V := dispBaseV
  let W := dispBaseW
  let P := dispBaseP
  let L := dispBaseL
  let F := secondShiftFormAt 5
  obtain ⟨hy,hT⟩ := second_disp_base_ok
  have h9 : (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11 := by
    rw [hT.P9,hT.P11,mul_assoc]
  have hx := disp_xs5 V W P L F.Xs (disp_special_coeff hy hT.cent hT.L7 hT.P10 h9).2.1
  have hu := disp_u5 (T:=T) (V:=V) (W:=W) (P:=P) (L:=L) (O:=Y%ₘT) hT.z4 (v_top hy hT.cent)
  obtain ⟨_,hv,hp,hw,_⟩ := w.grade
  have e0 : (P.coeff 11).fst=0 := (hp 11).1
  have h3 : (V.coeff 3).fst=0 := (hv 3).1
  have h4 : (V.coeff 4).snd=0 := (hv 4).1
  have h5 : (V.coeff 5).fst=0 := (hv 5).1
  have hW1 : (W.coeff 1).fst=0 := (hw 1).1
  have hW2 : (W.coeff 2).snd=0 := (hw 2).1
  have hJ : (tenJ W P L).snd=2*secondFiniteActualH1.snd :=
    (second_dual_heads hW2 hW1 (hv 6).1 h5).2.2.2.2.2.1
  have hmul : ∀ x y : DualNumber PencilSource, (x*y).snd=x.fst*y.snd+x.snd*y.fst := fun _ _ => rfl
  dsimp only
  constructor
  · rw [second_disp_intercept 3 (by decide),second_disp_intercept 6 (by decide)]
    dsimp only at hu
    have h := congrArg TrivSqZeroExt.snd hu
    simp only [TrivSqZeroExt.snd_add,TrivSqZeroExt.snd_sub,TrivSqZeroExt.snd_neg,
      TrivSqZeroExt.fst_sub,TrivSqZeroExt.fst_add,TrivSqZeroExt.fst_mul,hmul,
      e0,h3,h4,h5,mul_zero,zero_mul,zero_add,add_zero,sub_zero] at h
    exact h
  rw [show L.coeff 6=secondOriginalDualRow.f from hT.L6,
    show L.coeff 5=secondOriginalDualRow.g from hT.L5] at hx
  have h := congrArg TrivSqZeroExt.snd hx
  simp only [TrivSqZeroExt.snd_add,TrivSqZeroExt.snd_sub,TrivSqZeroExt.snd_neg,
    TrivSqZeroExt.fst_mul,hmul,hJ,h5,hW1,hW2,
    show (2:DualNumber PencilSource).snd=0 from rfl,
    show (3:DualNumber PencilSource).snd=0 from rfl,
    show (2:DualNumber PencilSource).fst=(2:PencilSource) from rfl,
    show (3:DualNumber PencilSource).fst=(3:PencilSource) from rfl,
    zero_mul,mul_zero,add_zero,zero_add] at h
  rw [neg_mul]
  exact h

#print axioms second_disp_intercept
#print axioms SecondShiftBand.five_coeff



open MF25.ReflectionSixthPacket.RatJet

theorem SecondShiftBand.five_norm {q : SecondActualPrime} (w : SecondShiftBand q) :
    let x := secondDispArgs q
    let F := secondShiftFormAt 5
    let A := secondDispScale
    let B := ratio29
    DispRed q (F.U.snd/A/B) (-dispValue x dispSourceC+5*dispValue x dispSourceB) ∧
    DispRed q (F.Xs.snd/A/B) (16*x 2-2*dispValue x biProjectedRow1) := by
  let A := secondDispScale
  let B := ratio29
  let P := dispBaseP
  let W := dispBaseW
  let v := secondV q
  let z := secondOriginalEvenRow
  let s := z.s
  obtain ⟨hu,hx⟩ := w.five_coeff
  obtain ⟨_,h6,_,h3⟩ := w.high_entries
  obtain ⟨_,_,hv5,hw2,hw1⟩ := w.head_entries
  have hf := w.read_norm.2.1
  have hg := w.shifted_small.2.2.1
  have h2 : DispRed q 2 2 := DispRed.num q 2
  have hm : DispRed q (-2) (-2) := by
    exact ((DispRed.small (show v 0<1 by rw [map_zero];exact zero_lt_one)).sub h2).via
      (by ring) (by ring)
  have hS : s≠0 := w.s_ne
  have hB : B≠0 := w.bounds.hb0
  have hA' : DispRed q A 0 := DispRed.small w.bounds.small
  have hsmall (d : PencilSource) (hd : DispRed q (s^2*d/B) 0) : DispRed q (d/A/B) 0 := by
    refine (hd.mul hA').via ?_ (by ring)
    change d/s⁻¹/B=s^2*d/B*s⁻¹
    field_simp
  have he := hsmall (P.coeff 11).snd w.tight_heads.1
  have h7 := hsmall (P.coeff 7).snd w.tight_heads.2.1
  have h₁ : DispRed q ((W.coeff 1).snd/B) 0 := by
    refine (hw1.mul (hA'.pow 2)).via ?_ (by ring)
    change (W.coeff 1).snd/B=s^2*(W.coeff 1).snd/B*(s⁻¹)^2
    field_simp
  have hd := DispRed.here (show v (dispBaseT.coeff 8).fst≤1 from (w.grade.1 8).2)
  have h0 : DispRed q 0 0 := DispRed.small (by rw [map_zero];exact zero_lt_one)
  dsimp only
  constructor
  · have hu' := ((h0.sub h3).add (hv5.mul h6)).add (w.fourth.mul (h7.sub (he.mul hd)))
    refine hu'.via ?_ (by ring)
    rw [hu]
    ring
  have hx' := ((((hm.mul w.HJ.1).add ((DispRed.num q 3).mul he)).sub
    ((h2.mul h₁).mul hf)).sub ((h2.mul hw2).mul hg)).add ((h2.mul hv5).mul hf)
  refine hx'.via ?_ (by ring)
  rw [hx]
  ring

#print axioms SecondShiftBand.five_norm



open MF25.ReflectionSixthPacket.RatJet

theorem SecondShiftBand.row9 {q : SecondActualPrime} (w : SecondShiftBand q) :
    let x := secondDispArgs q
    let m := fun p=>dispValue x p
    m biProjectedRow8-(x 13*m biProjectedRow5-2*(x 24*m biProjectedRow5))-
      m dispSourceC+5*m dispSourceB+x 5*(16*x 2-2*m biProjectedRow1)-x 3=0 := by
  let M := secondDispLow
  let V := dispBaseV
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let A := secondDispScale
  let B := ratio29
  let F := secondShiftFormAt 5
  let v := secondV q
  let H := w.bounds
  obtain ⟨_,_,_,_,_,_,hV,_,hXr,hZ⟩ := (second_shift_form q A B H.ha0 H.hb0 H.small.le H.param
    H.big H.a H.b H.d H.f H.g 5 (by decide)).1
  have hk := DispRed.here (show v F.V.fst≤1 from hV.2)
  have hl := DispRed.here (show v F.Xr.fst≤1 from hXr.2)
  have hz : DispRed q F.Z.fst 0 := DispRed.small (hZ.2.trans_lt H.small)
  have hA : DispRed q A 0 := DispRed.small H.small
  have hB : v B=1 := ratio29_unit q
  have h₃ : DispRed q ((V.coeff 3).snd/B) 0 := by
    apply DispRed.small
    have hs : v (V.coeff 3).snd≤v A*v B := (w.grade.2.1 3).2
    rw [map_div₀,hB,div_one]
    rw [hB,mul_one] at hs
    exact hs.trans_lt H.small
  have h₆ : DispRed q (V.coeff 6).fst 0 := DispRed.small ((w.grade.2.1 6).2.trans_lt H.small)
  have h₅ := w.head_entries.2.2.1
  obtain ⟨_,_,hg,_,ht,_,_,_,hr⟩ := w.read_norm
  have hr' := w.shifted_small.2.1
  obtain ⟨_,h10,h9,_,h5⟩ := w.low_entries
  obtain ⟨hU,hX⟩ := w.five_norm
  have h := disp_scale_five (M.coeff 5).snd (M.coeff 10).fst (M.coeff 9).snd
    (V.coeff 3).snd (V.coeff 4).fst (V.coeff 5).snd (V.coeff 6).fst
    z.t z.s u.r u.g F.U.snd F.V.fst F.Xs.snd F.Xr.fst F.Z.fst
    A B rfl w.s_ne H.hb0 w.odd5
  have a := (h5.sub ((h₃.sub (h₆.mul h₅)).mul (h10.mul hA))).sub (w.fourth.mul h9)
  have b := hU.add (ht.mul hX)
  have c := hr'.mul (hk.add (ht.mul hl))
  have d := ((DispRed.num q 3).mul (ht.pow 2)).mul hr'
  have result := (((((a.add b).add c).add ((hr.mul hA).mul hz)).sub hg).sub d).vanish h
  dsimp only
  linear_combination result

theorem SecondShiftBand.excluded {q : SecondActualPrime} (w : SecondShiftBand q) : False := by
  let y := secondShiftLabels q
  let u := dispFill y (secondDispParams q)
  obtain ⟨hy,ho⟩ := second_shift_labels q w.good w.odd w.a w.d w.f w.s
  obtain ⟨h4,h5,h6⟩ := w.rows456
  exact disp_remaining_excluded y hy ho u ⟨w.high_terms.1,w.scaled_pure.1,w.row3,
    h4,h5,h6,w.row7,w.row9⟩ w.finite_term w.high_terms.2

theorem second_quadratic_shift_excluded (q : SecondActualPrime) (hq : secondGood q)
    (ho : Odd (secondInertia q)) (ha : secondV q secondOriginalEvenRow.a≤1)
    (hd : secondV q secondOriginalEvenRow.d≤1) (hf : secondV q secondOriginalEvenRow.f≤1) :
    secondV q secondOriginalEvenRow.s≤max 1 (secondV q secondOriginalEvenRow.t) := by
  by_contra! hs
  exact SecondShiftBand.excluded (q:=q)
    ⟨hq,ho,ha,hd,hf,hs,second_shift_t_integral q hq ho ha hd hf hs⟩

#print axioms SecondShiftBand.row9
#print axioms SecondShiftBand.excluded
#print axioms second_quadratic_shift_excluded

end
end MultiplicationBudget.BReflection.Semilinear


namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insideHighOnly1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insideHighOnly2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insideHighOnly3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insideHighOnly4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insideHighOnly5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insideHighOnly6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insideHighOnly7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insideHighOnly8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insideHighOnly9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


/-- A pole is now witnessed by a divergent even coefficient already in
the top section. This predicate makes no use of displaced coordinates. -/
def secondHighPole (q : SecondActualPrime) : Prop :=
  let v := secondV q
  let z := secondOriginalEvenRow
  ¬(v z.a≤1 ∧ v z.d≤1 ∧ v z.f≤1)

theorem second_high_pole_iff (q : SecondActualPrime) (hq : secondGood q)
    (ho : Odd (secondInertia q)) :
    ¬actualUnscaledFinite src₂ familyTwo familyTwo_special q ↔ secondHighPole q := by
  rw [second_outer_iff q hq ho]
  unfold secondOuterPole secondHighPole
  dsimp only
  split
  · next h =>
      exact ⟨fun e=>fun _=>e.1.not_ge (second_quadratic_shift_excluded q hq ho
        h.1 h.2.1 h.2.2),fun he=>(he h).elim⟩
  next h => exact ⟨fun _=>h,fun _=>trivial⟩

def secondHighSet (ι : Fintype SecondActualPrime) : Finset SecondActualPrime := by
  classical
  letI := ι
  exact Finset.univ.filter fun q : SecondActualPrime =>
    secondGood q ∧ Odd (secondInertia q) ∧ secondHighPole q

theorem I₂_mod_high (ι : Fintype SecondActualPrime) :
    I₂ ι % 2=(secondHighSet ι).card % 2 := by
  classical
  let _ := ι
  rw [I₂_mod_count]
  have he : secondOddPoles ι=secondHighSet ι := by
    ext q
    rw [mem_secondOddPoles,secondHighSet,Finset.mem_filter,and_iff_right (Finset.mem_univ q)]
    constructor
    · rintro ⟨⟨hq,h⟩,ho⟩
      exact ⟨hq,ho,(second_high_pole_iff q hq ho).mp h⟩
    rintro ⟨hq,ho,h⟩
    exact ⟨⟨hq,(second_high_pole_iff q hq ho).mpr h⟩,ho⟩
  rw [he]

#print axioms secondHighPole
#print axioms second_high_pole_iff
#print axioms secondHighSet
#print axioms I₂_mod_high

end
end MultiplicationBudget.BReflection.Semilinear


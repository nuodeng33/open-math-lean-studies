import SecondPoleLinkShiftSlope
import SecondPoleLinkShiftDifference
import SecondPoleLinkHighExpansion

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

open MF25.ReflectionSixthPacket.RatJet

/-- Residues of the actual normalized low coefficients. -/
theorem SecondShiftBand.low_entries {q : SecondActualPrime} (w : SecondShiftBand q) :
    let x := secondDispArgs q
    let m := fun p=>dispValue x p
    let P := secondDispLow
    let A := secondDispScale
    let B := ratio29
    DispRed q ((P.coeff 11).snd/A/B) (m biProjectedRow3) ∧
    DispRed q ((P.coeff 10).fst/A) (m biProjectedRow4) ∧
    DispRed q ((P.coeff 9).snd/B) (m biProjectedRow5) ∧
    DispRed q ((P.coeff 7).snd/A/B)
      (m biProjectedRow6+1/4*(24*m biProjectedRow4+(x 8*x 10)*m biProjectedRow5)) ∧
    DispRed q ((P.coeff 5).snd/B) (m biProjectedRow8) := by
  let y := secondDispY q secondDispScale ratio29
  let x := secondDispArgs q
  have h30 : y 30=x 8*x 10 := by
    have h := second_shift_chart_target q secondDispScale w.bounds.ha0 w.bounds.param 30
    dsimp only at h
    rw [show dst₂ (30:Fin 31)%2=1 by decide,show (30:Fin 31).val%2=0 by decide,
      pow_one,pow_zero,div_one] at h
    exact h
  obtain ⟨hg,h11,h10,h9,h7,h5⟩ := second_disp_low_read q secondDispScale ratio29 w.bounds
  rw [w.match_values] at h11 h10 h9 h7 h5
  dsimp only [y] at h30
  rw [w.label29,h30,h10,h9] at h7
  exact ⟨⟨hg 11,h11⟩,⟨hg 10,h10⟩,⟨hg 9,h9⟩,⟨hg 7,sub_eq_iff_eq_add.mp h7⟩,⟨hg 5,h5⟩⟩

theorem disp_d_zero (q : SecondActualPrime) :
    dispValue (secondDispArgs q) dispSourceD=0 := by
  have h := shift_args_row2 (secondShiftLabels q) (dispFill (secondShiftLabels q) (secondDispParams q))
  rw [disp_recipe_2,←disp_read_D] at h
  exact h

theorem SecondShiftBand.high_entries {q : SecondActualPrime} (w : SecondShiftBand q) :
    let x := secondDispArgs q
    let m := fun p=>dispValue x p
    let Q := secondDispHigh
    let A := secondDispScale
    let B := ratio29
    DispRed q (Q 8).fst (m dispSourceP) ∧
    DispRed q ((Q 6).fst/A) (m dispSourceB) ∧
    DispRed q ((Q 5).snd/B) 0 ∧
    DispRed q ((Q 3).snd/A/B) (m dispSourceC+3*m dispSourceB) := by
  obtain ⟨hg,h8,h6,h5,h3⟩ := second_disp_high_read q secondDispScale ratio29 w.bounds
  rw [w.match_values] at h8 h6 h5 h3
  rw [disp_d_zero q] at h5
  rw [w.label29,h6,h5,mul_zero,add_zero] at h3
  refine ⟨⟨hg 8,h8⟩,⟨hg 6,h6⟩,⟨hg 5,h5⟩,⟨hg 3,?_⟩⟩
  exact (sub_eq_iff_eq_add.mp h3).trans (by ring)

#print axioms SecondShiftBand.low_entries
#print axioms disp_d_zero
#print axioms SecondShiftBand.high_entries



theorem second_disp_rest (j : ℕ) :
    let z := secondOriginalDualRow
    let Y := secondOriginalDualTarget
    let T := sectionT Y z
    (secondDispLow.coeff j)=dispRest Y T z.t z.c j := by
  dsimp only
  unfold secondDispLow finiteLowProgram
  simp only [finiteLowD,second_disp_section.2,coeff_sub,coeff_C_mul]
  rfl

theorem second_disp_top :
    let z := secondOriginalDualRow
    let Y := secondOriginalDualTarget
    let T := sectionT Y z
    let V := vOf Y T
    let W := wOf Y T
    let P := pOf Y T
    let e := P.coeff 11
    let M := secondDispLow.coeff
    M 11+z.s*e*W.coeff 2+2*z.s*z.r=0 ∧
    M 10+2*z.c*z.s-W.coeff 2*z.s^2-z.s*(P.coeff 8-T.coeff 9*e)+z.r*W.coeff 2*e=0 ∧
    M 9+2*z.c*z.r-W.coeff 1*z.s^2+2*V.coeff 6*z.s*z.r-z.s*(P.coeff 7-e*T.coeff 8)-
      z.r*P.coeff 8+z.r*e*T.coeff 9=0 := by
  let z := secondOriginalDualRow
  let Y := secondOriginalDualTarget
  let T := sectionT Y z
  have hy : Centered Y 32 := by
    change Centered secondOriginalDualTarget 32
    rw [←secondOriginalDual_target_eq]
    exact AffineB.F_top _
  have h : SectionOK Y z T := sectionT_ok hy z
  have h9 : (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11 := by
    rw [h.P9,h.P11,mul_assoc]
  have hr : z.r.fst=0 := second_original_colors.2.2.2.2.2.2.2.2.2.2
  have hr' : z.r^2=0 := by
    rw [pow_two]
    apply TrivSqZeroExt.ext
    · change z.r.fst*z.r.fst=0
      rw [hr,mul_zero]
    change z.r.fst*z.r.snd+z.r.snd*z.r.fst=0
    rw [hr,zero_mul,mul_zero,zero_add]
  dsimp only
  rw [second_disp_rest 11,second_disp_rest 10,second_disp_rest 9]
  exact disp_top_difference hy h.cent h.L7 h.P10 h9 z.t z.c z.s z.r hr' second_actual_low_vanish

theorem SecondShiftBand.middle_eq {q : SecondActualPrime} (w : SecondShiftBand q)
    (j : ℕ) (hj : j=5 ∨ j=7) :
    let z := secondOriginalDualRow
    let Y := secondOriginalDualTarget
    let T := sectionT Y z
    let V := vOf Y T
    let F := secondShiftFormAt j
    let M := secondDispLow.coeff
    M j-(V.coeff (j-2)-V.coeff 6*V.coeff j)*M 10-V.coeff (j-1)*M 9+
      z.s*(F.U+z.t*F.Xs)+z.r*(F.V+z.t*F.Xr)+z.s*z.r*F.Z-z.s^2*(lOf Y T).coeff j-
      3*z.t^2*(if j=5 then z.r else 0)=0 := by
  let z := secondOriginalDualRow
  let Y := secondOriginalDualTarget
  let T := sectionT Y z
  have hy : Centered Y 32 := by
    change Centered secondOriginalDualTarget 32
    rw [←secondOriginalDual_target_eq]
    exact AffineB.F_top _
  have h : SectionOK Y z T := sectionT_ok hy z
  have h9 : (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11 := by
    rw [h.P9,h.P11,mul_assoc]
  have H := w.bounds
  have hf := (second_shift_form q secondDispScale ratio29 H.ha0 H.hb0 H.small.le H.param
    H.big H.a H.b H.d H.f H.g j (by omega)).2
  dsimp only
  rw [second_disp_rest j,second_disp_rest 10,second_disp_rest 9]
  exact disp_middle_difference hy h.cent h.L7 h.P10 h9 z.t z.c z.s z.r j hj hf

#print axioms second_disp_rest
#print axioms second_disp_top
#print axioms SecondShiftBand.middle_eq



def dispBaseT := sectionT secondOriginalDualTarget secondOriginalDualRow
def dispBaseV := vOf secondOriginalDualTarget dispBaseT
def dispBaseW := wOf secondOriginalDualTarget dispBaseT
def dispBaseP := pOf secondOriginalDualTarget dispBaseT
def dispBaseL := lOf secondOriginalDualTarget dispBaseT

namespace SecondShiftBand
variable {q : SecondActualPrime} (w : SecondShiftBand q)

include w in
theorem s_ne : secondOriginalEvenRow.s≠0 :=
  (_root_.map_ne_zero (secondV q)).mp ((zero_lt_one.trans ((le_max_left _ _).trans_lt w.s)).ne')

theorem grade :
    let v := secondV q
    let g := secondFiniteValGrade v (v secondDispScale) (v ratio29) w.bounds.small.le
    g.Good dispBaseT ∧ g.Good dispBaseV ∧ g.Good dispBaseP ∧
    g.Good dispBaseW ∧ g.Good dispBaseL := by
  have H := w.bounds
  obtain ⟨ht,_,hv,hp,hw,hl⟩ := second_undisplaced_grade q secondDispScale ratio29 H.ha0 H.hb0
    H.small.le H.param H.big H.a H.b H.d H.f H.g
  exact ⟨ht,hv,hp,hw,hl⟩

include w in
theorem tight_heads :
    let z := secondOriginalEvenRow
    let B := ratio29
    let P := dispBaseP
    DispRed q (z.s^2*(P.coeff 11).snd/B) 0 ∧
    DispRed q (z.s^2*(P.coeff 7).snd/B) 0 ∧
    DispRed q (secondFiniteActualH1.snd/B) 0 ∧
    DispRed q (secondFiniteActualH.snd/B) 0 := by
  let A := secondDispScale
  let B := ratio29
  let V := secondV q
  let z := secondOriginalEvenRow
  let P := dispBaseP
  let H := secondFiniteActualH.snd
  let Q := secondFiniteActualH1.snd
  let D := secondFiniteActualH0.snd
  let hz := w.bounds
  have hproj := second_shift_high_project q A B hz.ha0 hz.hb0 hz.small hz.param hz.big
    hz.a hz.b hz.d hz.f hz.g
  have shrink (x : PencilSource) (hx : V (x/(A*B))≤1) : DispRed q (x/B) 0 := by
    apply DispRed.small
    rw [show x/B=A*(x/(A*B)) by
      have h : A≠0 := hz.ha0
      have h' : B≠0 := hz.hb0
      field_simp,map_mul]
    exact (mul_le_of_le_one_right zero_le hx).trans_lt hz.small
  have hH : DispRed q (H/B) 0 := shrink H (hproj 2).1
  have hQ : DispRed q (Q/B) 0 := shrink Q (hproj 1).1
  obtain ⟨_,hv,hp,hw,_⟩ := w.grade
  obtain ⟨_,_,_,_,hξ,_,hk,_⟩ := second_dual_heads (hw 2).1 (hw 1).1 (hv 6).1 (hv 5).1
  change z.x*H=3*(P.coeff 11).snd at hξ
  change P.coeff 7-P.coeff 11*dispBaseV.coeff 4=secondFiniteActualH0 at hk
  have hx := w.read_norm.2.2.2.1
  have h3 : DispRed q 3 3 := DispRed.num q 3
  have h6 : DispRed q 6 6 := DispRed.num q 6
  have he : DispRed q (z.s^2*(P.coeff 11).snd/B) 0 := by
    refine ((hx.mul hH).div h3 (by norm_num)).via ?_ (by ring)
    change z.s^2*(P.coeff 11).snd/B=z.s^2*z.x*(H/B)/3
    rw [show z.s^2*z.x*(H/B)=z.s^2*(z.x*H)/B by ring,hξ]
    ring
  have hx₀ : DispRed q z.x 0 := by
    have hs : DispRed q A 0 := DispRed.small hz.small
    refine (hx.mul (hs.pow 2)).via ?_ (by ring)
    change z.x=z.s^2*z.x*(z.s⁻¹)^2
    have hs0 : z.s≠0 := w.s_ne
    field_simp
  have hd : DispRed q (z.s^2*D/B) 0 := by
    have eq : H*z.x^2=6*D+6*z.x*Q := secondFiniteActual_high_zero
    refine ((((hx.mul hx₀).mul hH).sub ((h6.mul hx).mul hQ)).div h6
      (by norm_num)).via ?_ (by ring)
    change z.s^2*D/B=(z.s^2*z.x*z.x*(H/B)-6*(z.s^2*z.x)*(Q/B))/6
    rw [show z.s^2*z.x*z.x*(H/B)=z.s^2*(H*z.x^2)/B by ring,eq]
    ring
  refine ⟨he,?_,hQ,hH⟩
  have hk' := congrArg TrivSqZeroExt.snd hk
  change (P.coeff 7).snd-((P.coeff 11).fst*(dispBaseV.coeff 4).snd+
    (P.coeff 11).snd*(dispBaseV.coeff 4).fst)=D at hk'
  rw [show (P.coeff 11).fst=0 from (hp 11).1,zero_mul,zero_add] at hk'
  refine (hd.add (he.mul (DispRed.here (show V (dispBaseV.coeff 4).fst≤1 from
    (hv 4).2)))).via ?_ (by ring)
  rw [←hk']
  ring

end SecondShiftBand

#print axioms dispBaseT
#print axioms dispBaseV
#print axioms dispBaseW
#print axioms dispBaseP
#print axioms dispBaseL
#print axioms SecondShiftBand.s_ne
#print axioms SecondShiftBand.grade
#print axioms SecondShiftBand.tight_heads

end
end MultiplicationBudget.BReflection.Semilinear

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB MultiplicationBudget.StagesB
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 28000

variable {R : Type} [CommRing R] [Nontrivial R]

theorem disp_fourth {Y T : R[X]} (hy : Centered Y 32) (ht : Centered T 12) :
    let V := vOf Y T
    V.coeff 4=Y.coeff 28-2*T.coeff 8-2*V.coeff 6*T.coeff 10-T.coeff 10*T.coeff 10 := by
  let V := vOf Y T
  have hv : Centered V 8 := v_top hy ht
  have hu : Centered (T*T) 24 := ht.mul ht
  have hR : (Y%ₘT).natDegree < 12 := rem_bound ht.monic ht.degree (by decide)
  have hTP : (T*pOf Y T).natDegree ≤ 23 := natDegree_mul_le.trans (by
    have h : (pOf Y T).natDegree<12 := p_bound ht
    rw [ht.degree]
    omega)
  have hY : Y.coeff 28=(T*T*V).coeff 28 := by
    have h := congrArg (fun p : R[X] => p.coeff 28) (v_decompose Y T)
    change (Y%ₘT+T*pOf Y T+T*T*V).coeff 28=Y.coeff 28 at h
    rw [coeff_add,coeff_add,coeff_eq_zero_of_natDegree_lt (by omega : (Y%ₘT).natDegree<28),
      coeff_eq_zero_above hTP (by decide : 23<28),zero_add,zero_add] at h
    exact h.symm
  have b2 : (T*T).coeff 22=2*(T.coeff 10) := by
    rw [coeff_window ht.degree.le ht.degree.le 22 (by decide)]
    change 0+T.coeff 10*T.coeff 12+T.coeff 11*T.coeff 11+T.coeff 12*T.coeff 10=2*(T.coeff 10)
    rw [ht.top,ht.prev (by decide)]
    ring
  have b3 : (T*T).coeff 21=2*(T.coeff 9) := by
    rw [coeff_window ht.degree.le ht.degree.le 21 (by decide)]
    change 0+T.coeff 9*T.coeff 12+T.coeff 10*T.coeff 11+T.coeff 11*T.coeff 10+T.coeff 12*T.coeff 9=2*(T.coeff 9)
    rw [ht.top,ht.prev (by decide)]
    ring
  have b4 : (T*T).coeff 20=(T.coeff 10)*(T.coeff 10)+2*(T.coeff 8) := by
    rw [coeff_window ht.degree.le ht.degree.le 20 (by decide)]
    change 0+T.coeff 8*T.coeff 12+T.coeff 9*T.coeff 11+T.coeff 10*T.coeff 10+T.coeff 11*T.coeff 9+T.coeff 12*T.coeff 8=(T.coeff 10)*(T.coeff 10)+2*(T.coeff 8)
    rw [ht.top,ht.prev (by decide)]
    ring
  dsimp only
  rw [hY,coeff_window hu.degree.le hv.degree.le 28 (by decide)]
  change V.coeff 4=0+(T*T).coeff 20*V.coeff 8+(T*T).coeff 21*V.coeff 7+
    (T*T).coeff 22*V.coeff 6+(T*T).coeff 23*V.coeff 5+(T*T).coeff 24*V.coeff 4-
      2*T.coeff 8-2*V.coeff 6*T.coeff 10-T.coeff 10*T.coeff 10
  rw [hu.top,hu.prev (by decide),hv.top,hv.prev (by decide),b2,b3,b4]
  ring

#print axioms disp_fourth
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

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


theorem SecondShiftBand.fourth {q : SecondActualPrime} (w : SecondShiftBand q) :
    let x := secondDispArgs q
    DispRed q (dispBaseV.coeff 4).fst (x 13-2*x 24) := by
  let Y := secondOriginalDualTarget
  let z := secondOriginalDualRow
  let T := dispBaseT
  let V := dispBaseV
  have hy : Centered Y 32 := by
    change Centered secondOriginalDualTarget 32
    rw [←secondOriginalDual_target_eq]
    exact AffineB.F_top _
  have hT : SectionOK Y z T := sectionT_ok hy z
  have h : V.coeff 4=Y.coeff 28-2*T.coeff 8-2*V.coeff 6*T.coeff 10-T.coeff 10*T.coeff 10 :=
    disp_fourth hy hT.cent
  have h28 : Y.coeff 28=(⟨secondOriginalTargetLabels 28,0⟩:DualNumber PencilSource) :=
    second_dual_ground 28
  rw [h28,hT.d,hT.a] at h
  have h' := congrArg TrivSqZeroExt.fst h
  have ha : DispRed q z.a.fst 0 := DispRed.small (w.bounds.a.trans_lt w.bounds.small)
  have hv : DispRed q (V.coeff 6).fst 0 :=
    DispRed.small ((w.grade.2.1 6).2.trans_lt w.bounds.small)
  have h2 : DispRed q 2 2 := DispRed.num q 2
  have hm : DispRed q (secondOriginalTargetLabels 28) (secondY q 28) := by
    have he : secondOriginalTargetLabels 28=secondTrueY 28 := by
      change secondTrueY 28*trueParam^(dst₂ (28:Fin 31)%2)=_
      rw [show dst₂ (28:Fin 31)%2=0 by decide,pow_zero,mul_one]
    rw [he]
    exact ⟨(secondAdic_trueLabels_unit q 28).le,second_residue_ground q 28⟩
  have hd : DispRed q z.d.fst (secondDispArgs q 24) := DispRed.here w.d
  refine (((hm.sub (h2.mul hd)).sub ((h2.mul hv).mul ha)).sub (ha.mul ha)).via h' ?_
  change secondY q 28-2*secondDispArgs q 24-2*0*0-0*0=secondY q 28-2*secondDispArgs q 24
  ring

#print axioms SecondShiftBand.fourth

end
end MultiplicationBudget.BReflection.Semilinear

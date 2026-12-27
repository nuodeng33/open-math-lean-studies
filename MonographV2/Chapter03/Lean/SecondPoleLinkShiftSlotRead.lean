import SecondPoleLinkShiftLead
import SecondPoleLinkShiftResidue
import SecondPoleLinkShiftDirection

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.OrderedB MultiplicationBudget.StagesB
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]

variable {R : Type} [CommRing R]

theorem disp_four_raw {V W : R[X]} (hv : Centered V 8) (hw : Centered W 4) (T P L O : R[X]) :
    let F := shiftForm T V W P L O
    let e := P.coeff 11
    let h := 0-P.coeff 6+e*T.coeff 7
    let a := P.coeff 8-T.coeff 9*e
    let b := P.coeff 7-e*T.coeff 8
    (F 6).U=0-P.coeff 4+e*T.coeff 5-h*V.coeff 6+
      (V.coeff 4-V.coeff 6*V.coeff 6)*a+V.coeff 5*b ∧
    (F 6).Xs= -2*L.coeff 4+2*L.coeff 6*V.coeff 6 ∧
    (F 3).U=0-P.coeff 1+e*T.coeff 2-h*V.coeff 3+
      (V.coeff 1-V.coeff 6*V.coeff 3)*a+V.coeff 2*b ∧
    (F 3).Xs= -2*L.coeff 1+e*W.coeff 2+2*L.coeff 6*V.coeff 3 := by
  have hz : V.coeff 7=0 := hv.prev (by decide)
  have h5 := coeff_eq_zero_of_natDegree_lt (hw.degree.le.trans_lt (by decide : 4<5))
  have h7 := coeff_eq_zero_of_natDegree_lt (hw.degree.le.trans_lt (by decide : 4<7))
  norm_num [shiftForm,shiftColumn,shiftCross,shiftOrigin,cut,coeff_add,coeff_sub,
    coeff_C_mul,coeff_X_pow_mul',coeff_X_mul,coeff_C,coeff_X_pow,hz,h5,h7]

theorem disp_four_scalar {V W T P L O : (DualNumber K)[X]}
    (hv : Centered V 8) (hw : Centered W 4)
    (v1 : (V.coeff 1).fst=0) (v3 : (V.coeff 3).fst=0) (v5 : (V.coeff 5).fst=0)
    (p7 : (P.coeff 7).fst=0) (p11 : (P.coeff 11).fst=0)
    (t9 : (T.coeff 9).fst=0) :
    let F := shiftForm T V W P L O
    let e := (P.coeff 11).snd
    let z := (P.coeff 6).fst-(V.coeff 6).fst*(P.coeff 8).fst
    (F 6).U.fst-(-(P.coeff 4).fst+(V.coeff 4).fst*(P.coeff 8).fst)=z*(V.coeff 6).fst ∧
    (F 6).Xs.fst-(-2*(L.coeff 4).fst)=2*(L.coeff 6).fst*(V.coeff 6).fst ∧
    (F 3).U.snd-(-(P.coeff 1).snd+(V.coeff 1).snd*(P.coeff 8).fst)=
      e*(T.coeff 2).fst+z*(V.coeff 3).snd+
      (V.coeff 2).fst*((P.coeff 7).snd-e*(T.coeff 8).fst) ∧
    (F 3).Xs.snd-(-2*(L.coeff 1).snd)=e*(W.coeff 2).fst+2*(L.coeff 6).fst*(V.coeff 3).snd := by
  obtain ⟨h1,h2,h3,h4⟩ := disp_four_raw hv hw T P L O
  dsimp only
  rw [h1,h2,h3,h4]
  simp only [TrivSqZeroExt.fst_mul,TrivSqZeroExt.fst_add,TrivSqZeroExt.fst_neg,
    TrivSqZeroExt.fst_sub,TrivSqZeroExt.fst_zero,TrivSqZeroExt.snd_zero,
    TrivSqZeroExt.snd_add,TrivSqZeroExt.snd_sub,TrivSqZeroExt.snd_neg,
    show ∀ a b : DualNumber K, (a*b).snd=a.fst*b.snd+a.snd*b.fst from fun _ _ => rfl,
    show (2:DualNumber K).fst=(2:K) from rfl,show (2:DualNumber K).snd=0 from rfl,
    v1,v3,v5,p7,p11,t9,mul_zero,zero_mul,zero_add,add_zero,sub_zero]
  exact ⟨by ring,by ring,by ring,by ring⟩

#print axioms disp_four_raw
#print axioms disp_four_scalar
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.OrderedB MultiplicationBudget.StagesB
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
variable {D : Type} [CommRing D] [IsLocalRing D]
  (v : Valuation K Γ) (i : D →+* K) (hi : Function.Injective i)
  (hv : ∀ x, (∃ a, i a=x) ↔ v x≤1)
include hi hv

theorem take_gap {x y : K} (hy : v y≤1) (h : v (x-y)<1) :
    takeResidue i x=takeResidue i y := by
  have hh := take_add v i hi hv _ _ h.le hy
  rwa [sub_add_cancel,take_small v i hi hv _ h,zero_add] at hh

theorem take_gap_add {x y a b : K} (hy : v y≤1) (ha : v a≤1) (hb : v b≤1)
    (h : v (x-(-y+a*b))<1) :
    takeResidue i x= -takeResidue i y+takeResidue i a*takeResidue i b := by
  obtain ⟨u,rfl⟩ := (hv y).mpr hy
  have hu : v (-i u)≤1 := by rwa [v.map_neg]
  have hab : v (a*b)≤1 := by rw [map_mul];exact (mul_le_of_le_one_left zero_le ha).trans hb
  rw [take_gap v i hi hv (v.map_add_le hu hab) h,take_add v i hi hv _ _ hu hab,
    take_mul v i hi hv _ _ ha hb,←map_neg i,take_from i hi,take_from i hi,map_neg]

theorem take_gap_two {x y : K} (h2 : v 2=1) (hy : v y≤1) (h : v (x-(-2*y))<1) :
    takeResidue i x= -2*takeResidue i y := by
  obtain ⟨u,rfl⟩ := (hv y).mpr hy
  have hu : v (-2*i u)≤1 := by rwa [map_mul,v.map_neg,h2,one_mul]
  rw [take_gap v i hi hv hu h,show -2*i u=i (-2*u) by rw [map_mul,map_neg,map_ofNat],
    take_from i hi,take_from i hi,map_mul,map_neg,map_ofNat]

theorem take_four (A : Γ) (hA : A<1) (h2 : v 2=1)
    {V W T P L O : (DualNumber K)[X]}
    (hc : Centered V 8) (hw : Centered W 4)
    (hT : (secondFiniteValGrade v A (v 1) hA.le).Good T)
    (hV : (secondFiniteValGrade v A (v 1) hA.le).Good V)
    (hP : (secondFiniteValGrade v A (v 1) hA.le).Good P)
    (hW : (secondFiniteValGrade v A (v 1) hA.le).Good W)
    (hL : (secondFiniteValGrade v A (v 1) hA.le).Good L) :
    let F := shiftForm T V W P L O
    let r := takeResidue i
    (r (F 6).U.fst,r (F 6).Xs.fst,r (F 3).U.snd,r (F 3).Xs.snd)=
      (-r (P.coeff 4).fst+r (V.coeff 4).fst*r (P.coeff 8).fst,-2*r (L.coeff 4).fst,
       -r (P.coeff 1).snd+r (V.coeff 1).snd*r (P.coeff 8).fst,-2*r (L.coeff 1).snd) := by
  let z := (P.coeff 6).fst-(V.coeff 6).fst*(P.coeff 8).fst
  have hAB : A*v 1<1 := by rwa [map_one,mul_one]
  have he : v (P.coeff 11).snd<1 := lt_of_le_of_lt (hP 11).2 hAB
  have h6 : v (V.coeff 6).fst<1 := lt_of_le_of_lt (hV 6).2 hA
  have h3 : v (V.coeff 3).snd<1 := lt_of_le_of_lt (hV 3).2 hAB
  have aux {x y : K} (hx : v x<1) (hy : v y≤1) : v (x*y)<1 := by
    rw [map_mul];exact (mul_le_of_le_one_right zero_le hy).trans_lt hx
  have hz : v z<1 := v.map_sub_lt (lt_of_le_of_lt (hP 6).2 hA) (aux h6 (hP 8).2)
  have hL6 : v (2*(L.coeff 6).fst)<1 := by
    rw [map_mul,h2,one_mul];exact lt_of_le_of_lt (hL 6).2 hA
  obtain ⟨a,b,c,d⟩ := disp_four_scalar (T:=T) (P:=P) (L:=L) (O:=O) hc hw
    (hV 1).1 (hV 3).1 (hV 5).1 (hP 7).1 (hP 11).1 (hT 9).1
  dsimp only
  refine Prod.ext (take_gap_add v i hi hv (hP 4).2 (hV 4).2 (hP 8).2 ?_)
    (Prod.ext (take_gap_two v i hi hv h2 (hL 4).2 ?_)
      (Prod.ext (take_gap_add v i hi hv (le_trans (hP 1).2 (map_one v).le)
        (le_trans (hV 1).2 (map_one v).le) (hP 8).2 ?_)
        (take_gap_two v i hi hv h2 (le_trans (hL 1).2 (map_one v).le) ?_)))
  · rw [a]
    exact aux hz h6.le
  · rw [b]
    exact aux hL6 h6.le
  · rw [c]
    exact v.map_add_lt (v.map_add_lt (aux he (le_trans (hT 2).2 hA.le)) (aux hz h3.le))
      (aux (lt_of_le_of_lt (hV 2).2 hA)
        (v.map_sub_le (le_trans (hP 7).2 hAB.le) (aux he (hT 8).2).le))
  rw [d]
  exact v.map_add_lt (aux he (le_trans (hW 2).2 hA.le)) (aux hL6 h3.le)

#print axioms take_gap
#print axioms take_gap_add
#print axioms take_gap_two
#print axioms take_four
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open MultiplicationBudget.PencilTwist MultiplicationBudget.Ch3Shift
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 26000
variable {E : Type} [Field E] [CharZero E]

theorem disp_slots_scale (z : Fin 31→E) (r : E) :
    dispSlots (z 28) (z 24) (z 20) (24*r) (r*z 25) (r*z 21) (z 16) (r*z 13) (z 17)=
      (dispFConst z-z 16,dispF1 z,r*(dispJConst z-z 13+3*(dispFConst z-z 16)),
        r*(dispJ1 z+3*dispF1 z)) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    dsimp only [dispSlots,dispFConst,dispF1,dispJConst,dispJ1,shiftMissing] <;> ring

theorem disp_slots_identity (y : Fin 31→E) (d : E) (hy : y 29≠0) :
    let z := shiftLabels y d
    let r := shiftRatio y
    dispSlots (y 28) (y 24) (y 20) (y 29) (y 25) (y 21) (y 16) (y 13) d=
      (dispFConst z-z 16,dispF1 z,r*(dispJConst z-z 13+3*(dispFConst z-z 16)),
        r*(dispJ1 z+3*dispF1 z)) := by
  let z := shiftLabels y d
  let r := shiftRatio y
  have hr : r≠0 := div_ne_zero hy (by norm_num)
  have h := disp_slots_scale z r
  have h29 : 24*r=y 29 := by unfold r shiftRatio; ring
  have h25 : r*z 25=y 25 := mul_div_cancel₀ _ hr
  have h21 : r*z 21=y 21 := mul_div_cancel₀ _ hr
  have h13 : r*z 13=y 13 := mul_div_cancel₀ _ hr
  rw [h29,h25,h21,h13] at h
  exact h

#print axioms disp_slots_scale
#print axioms disp_slots_identity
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


/-- Both constant and linear parts of the two displacement quadratics
read at the actual prime, before dividing by the common odd scale. -/
theorem second_shift_low_slots (q : SecondActualPrime) (hq : secondGood q)
    (ha : secondV q secondOriginalEvenRow.a≤1)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (hf : secondV q secondOriginalEvenRow.f≤1)
    (hs : max 1 (secondV q secondOriginalEvenRow.t)<secondV q secondOriginalEvenRow.s) :
    let r := takeResidue (primeToField (secondIdeal q))
    let y := secondShiftLabels q
    let ρ := shiftRatio (secondY q)
    let F := secondShiftFormAt
    (r (F 6).U.fst,r (F 6).Xs.fst,r (F 3).U.snd,r (F 3).Xs.snd)=
      (dispFConst y-y 16,dispF1 y,ρ*(dispJConst y-y 13+3*(dispFConst y-y 16)),
        ρ*(dispJ1 y+3*dispF1 y)) := by
  let V := secondV q
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let Y := secondOriginalDualTarget
  let w := secondOriginalDualRow
  let T := sectionT Y w
  let P := pOf Y T
  let L := lOf Y T
  let Z := vOf Y T
  let W := wOf Y T
  obtain ⟨_,_,_,_,hb,_,_,_,_,hg,_⟩ := second_shift_scales q hq ha hd hf hs
  obtain ⟨A,hA⟩ := second_choose_high q z.a z.f trueParam
  have hz : trueParam≠0 := fun h =>
    X_ne_zero ((IsFractionRing.injective PolySource PencilSource) (h.trans (map_zero _).symm))
  have hp : V trueParam<1 := secondAdic_trueParam_small q
  have hParam : V trueParam≤V A := (le_max_right _ _).trans hA.ge
  have hA₀ := (_root_.map_ne_zero V).mp
    ((pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr hz)).trans_le hParam).ne'
  have hA₁ : V z.a≤V A := (le_max_left _ _).trans ((le_max_left _ _).trans hA.ge)
  have hA₂ : V z.f≤V A := (le_max_right _ _).trans ((le_max_left _ _).trans hA.ge)
  obtain ⟨ha',hf'⟩ := actualSecondHigh_a_f_small q hq ha hf
  have hA' : V A<1 := hA.trans_lt (max_lt (max_lt ha' hf') hp)
  have hy : Centered Y 32 := by
    rw [show Y=secondOriginalDualTarget from rfl,←secondOriginalDual_target_eq]
    exact AffineB.F_top _
  have ht : SectionOK Y w T := sectionT_ok hy _
  have hb₁ : V u.b≤V 1 := hb.trans (map_one V).ge
  have hg₁ : V u.g≤V 1 := hg.le.trans (map_one V).ge
  let i := primeToField (secondIdeal q)
  have hi := primeToField_injective (secondIdeal q)
  have hv : ∀ x, (∃ a, i a=x) ↔ V x≤1 := second_scalar_local_iff q
  obtain ⟨hT,_,hV,hP,hW,hL⟩ := second_undisplaced_grade q A 1 hA₀ one_ne_zero hA'.le
    hParam (map_one V).ge hA₁ hb₁ hd hA₂ hg₁
  have h := take_four V i hi hv (V A) hA' (secondAdic_nat_unit q 2 (by decide))
    (V:=Z) (W:=W) (T:=T) (P:=P) (L:=L) (O:=Y%ₘT) (v_top hy ht.cent)
    (w_top hy ht.cent) hT hV hP hW hL
  have hh := (second_shift_residue_slots q hq ha hd hf hs).2
  have hi' : AlgebraicIndependent ℚ (secondY q) := (physicalLabels_degree (A:=C₂) (secondIdeal q)).1
  have hu := disp_slots_identity (secondY q) (takeResidue i z.d) (hi'.ne_zero 29)
  exact h.trans (hh.trans hu)

#print axioms second_shift_low_slots

end
end MultiplicationBudget.BReflection.Semilinear

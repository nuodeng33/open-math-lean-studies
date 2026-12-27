import SecondPoleLinkShiftCenter
import SecondPoleLinkColumnA
import SecondPoleLinkShiftCubic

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


theorem second_shift_center_residue (q : SecondActualPrime) (x y : PencilSource)
    (hx : secondV q x≤1) (hy : secondV q y≤1) (hs : secondV q (3*x-y)<1) :
    let r := takeResidue (primeToField (secondIdeal q))
    3*r x-r y=0 := by
  let i := primeToField (secondIdeal q)
  let V := secondV q
  have hi := primeToField_injective (secondIdeal q)
  have hv : ∀ x, (∃ a, i a=x) ↔ V x≤1 := second_scalar_local_iff q
  obtain ⟨a,rfl⟩ := (hv x).mpr hx
  obtain ⟨b,rfl⟩ := (hv y).mpr hy
  have hu : V (i (3*a-b))<1 := by
    rwa [map_sub,map_mul,map_ofNat]
  have hh := strict_zero V i hi hv _ hu
  rw [map_sub,map_mul,map_ofNat] at hh
  dsimp only
  rw [take_from i hi,take_from i hi]
  exact hh

/-- The actual second pencil at a quadratic pole cuts out the cubic
in d on the genuine residue labels. -/
theorem second_shift_residue_slots (q : SecondActualPrime) (hq : secondGood q)
    (ha : secondV q secondOriginalEvenRow.a≤1)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (hf : secondV q secondOriginalEvenRow.f≤1)
    (hS : max 1 (secondV q secondOriginalEvenRow.t)<secondV q secondOriginalEvenRow.s) :
    let y := secondY q
    let d := takeResidue (primeToField (secondIdeal q)) secondOriginalEvenRow.d
    let r := takeResidue (primeToField (secondIdeal q))
    let Y := secondOriginalDualTarget
    let T := sectionT Y secondOriginalDualRow
    let Z := vOf Y T
    let P := pOf Y T
    let L := lOf Y T
    shiftCubic (y 28) (y 24) (y 20) (y 29) (y 25) (y 21) (y 17) d=0 ∧
      (-r (P.coeff 4).fst+r (Z.coeff 4).fst*r (P.coeff 8).fst,-2*r (L.coeff 4).fst,
       -r (P.coeff 1).snd+r (Z.coeff 1).snd*r (P.coeff 8).fst,-2*r (L.coeff 1).snd)=
        dispSlots (y 28) (y 24) (y 20) (y 29) (y 25) (y 21) (y 16) (y 13) d := by
  let V := secondV q
  let Y := secondOriginalDualTarget
  let w := secondOriginalDualRow
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let T := sectionT Y w
  let i := primeToField (secondIdeal q)
  have hi := primeToField_injective (secondIdeal q)
  have hv : ∀ x, (∃ a, i a=x) ↔ V x≤1 := second_scalar_local_iff q
  obtain ⟨A,hA⟩ := second_choose_high q z.a z.f trueParam
  have hz : trueParam≠0 := fun h =>
    X_ne_zero ((IsFractionRing.injective PolySource PencilSource) (h.trans (map_zero _).symm))
  have hs : V trueParam<1 := secondAdic_trueParam_small q
  have hParam : V trueParam≤V A := (le_max_right _ _).trans hA.ge
  have hA₀ := (_root_.map_ne_zero V).mp
    ((pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr hz)).trans_le hParam).ne'
  have hA₁ : V z.a≤V A := (le_max_left _ _).trans ((le_max_left _ _).trans hA.ge)
  have hA₂ : V z.f≤V A := (le_max_right _ _).trans ((le_max_left _ _).trans hA.ge)
  obtain ⟨ha',hf'⟩ := actualSecondHigh_a_f_small q hq ha hf
  have hA' : V A<1 := hA.trans_lt (max_lt (max_lt ha' hf') hs)
  have hy : Centered Y 32 := by
    rw [show Y=secondOriginalDualTarget from rfl,←secondOriginalDual_target_eq]
    exact AffineB.F_top _
  have ht : SectionOK Y w T := sectionT_ok hy _
  let p := oddColumn V i (V A) (V 1) hA' (map_one V).le hi hv
  have hb' (j : Fin 31) (h : j.val%2=0) (h' : dst₂ j%2=0) :
      p.fst (Y.coeff j.val)=secondY q j := by
    change takeResidue i (secondOriginalDualTarget.coeff j.val).fst=_
    rw [second_label_b j h h']
    exact second_residue_ground q j
  have hc' (j : Fin 31) (h : j.val%2≠0) (h' : dst₂ j%2=0) :
      p.snd (Y.coeff j.val)=secondY q j := by
    change takeResidue i (secondOriginalDualTarget.coeff j.val).snd=_
    rw [second_label_c j h h']
    exact second_residue_ground q j
  have h29 : secondOriginalTargetLabels 29=secondTrueY 29 := by
    rw [secondOriginalTargetLabels,scale,show dst₂ (29:Fin 31)%2=0 by decide,pow_zero,mul_one]
  obtain ⟨_,_,_,hβ,hb,_,_,_,_,hg,_⟩ := second_shift_scales q hq ha hd hf hS
  have hgap : V (3*u.b-secondTrueY 29)<1 := by
    have hr : V ratio29=1 := ratio29_unit q
    have hr0 := (_root_.map_ne_zero V).mp (show V ratio29≠0 by rw [hr];exact one_ne_zero)
    have e : 3*u.b-secondTrueY 29=3*(shiftb+ratio29) := by
      rw [shiftb_physical,secondFiniteShiftedB,ratio29,
      show algebraMap ℚ PencilSource (3/8)=3/8 by norm_num,h29]
      change 3*u.b-secondTrueY 29=3*(u.b-3/8*secondTrueY 29+secondTrueY 29/24)
      ring
    change V (shiftb/ratio29+1)<1 at hβ
    rw [show shiftb/ratio29+1=(shiftb+ratio29)/ratio29 by rw [add_div,div_self hr0],
      map_div₀,hr,div_one] at hβ
    rwa [e,map_mul,show V 3=1 from secondAdic_nat_unit q 3 (by decide),one_mul]
  have hshift := second_shift_center_residue q u.b (secondTrueY 29)
    hb (secondAdic_trueLabels_unit q 29).le hgap
  have h29' : p.d Y 7=secondY q 29 := hc' 29 (by decide) (by decide)
  have hb₁ : V u.b≤V 1 := hb.trans (map_one V).ge
  have hg₁ : V u.g≤V 1 := hg.le.trans (map_one V).ge
  obtain ⟨hT,hO,hV,hP,hW,hL⟩ := second_undisplaced_grade q A 1 hA₀ one_ne_zero hA'.le
    hParam (map_one V).ge hA₁ hb₁ hd hA₂ hg₁
  let Z := vOf Y T
  let P := pOf Y T
  have hP9 : p.d P 2=0 := by
    have h : (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11 := by
      rw [ht.P9,ht.P11,mul_assoc]
    change p.snd ((pOf Y T).coeff 9)=0
    rw [h,p.snd_mul rfl (hV 6) (hP 11),p.fst_vanish (hV 6) (by decide),
      p.fst_vanish (hP 11) (by decide),zero_mul,mul_zero,zero_add]
  have hl : p.d (lOf Y T) 1=0 := by
    change takeResidue i ((lOf Y T).coeff 5).snd=0
    rw [ht.L5]
    exact take_small V i hi hv _ hg
  have hT9 : 3*p.d T 2-p.d Y 7=0 := by
    rw [h29',←second_residue_ground]
    change 3*takeResidue i (T.coeff 9).snd-takeResidue i (secondTrueY 29)=0
    rw [ht.b]
    exact hshift
  have hP5 : p.d P 1=p.d Z 1*p.b P 2 := by
    let a := (P.coeff 5).snd
    let b := (Z.coeff 5).snd
    let c := (P.coeff 8).fst
    have he : V (a-b*c)<1 := second_shift_seven q hq ha hd hf hS
    have vb : V b≤1 := le_trans (hV 5).2 (map_one V).le
    have vc : V c≤1 := (hP 8).2
    have vbc : V (b*c)≤1 := by rw [map_mul];exact (mul_le_mul_of_nonneg_right vb zero_le).trans ((one_mul _).le.trans vc)
    have hh := take_add V i hi hv (a-b*c) (b*c) he.le vbc
    rw [sub_add_cancel,take_small V i hi hv _ he,zero_add,take_mul V i hi hv b c vb vc] at hh
    exact hh
  have h := p.projected_shift_cubic hy ht.cent hT hO hV hP hW hL ht.z0 ht.z4 hl hP9 hP5 hT9
  have h28 : p.b Y 7=secondY q 28 := hb' 28 (by decide) (by decide)
  have h24 : p.b Y 6=secondY q 24 := hb' 24 (by decide) (by decide)
  have h20 : p.b Y 5=secondY q 20 := hb' 20 (by decide) (by decide)
  have h25 : p.d Y 6=secondY q 25 := hc' 25 (by decide) (by decide)
  have h21 : p.d Y 5=secondY q 21 := hc' 21 (by decide) (by decide)
  have h17 : p.d Y 4=secondY q 17 := hc' 17 (by decide) (by decide)
  have h16 : p.b Y 4=secondY q 16 := hb' 16 (by decide) (by decide)
  have h13 : p.d Y 3=secondY q 13 := hc' 13 (by decide) (by decide)
  have h8 : p.b T 2=takeResidue i z.d := by
    change takeResidue i (T.coeff 8).fst=_
    rw [ht.d]
    rfl
  dsimp only at h
  rw [h28,h24,h20,h29',h25,h21,h17,h16,h13,h8] at h
  exact h

theorem second_shift_cubic_residue (q : SecondActualPrime) (hq : secondGood q)
    (ha : secondV q secondOriginalEvenRow.a≤1)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (hf : secondV q secondOriginalEvenRow.f≤1)
    (hS : max 1 (secondV q secondOriginalEvenRow.t)<secondV q secondOriginalEvenRow.s) :
    let y := secondY q
    let d := takeResidue (primeToField (secondIdeal q)) secondOriginalEvenRow.d
    shiftCubic (y 28) (y 24) (y 20) (y 29) (y 25) (y 21) (y 17) d=0 := by
  exact (second_shift_residue_slots q hq ha hd hf hS).1

#print axioms second_shift_residue_slots
#print axioms second_shift_center_residue
#print axioms second_shift_cubic_residue

end
end MultiplicationBudget.BReflection.Semilinear


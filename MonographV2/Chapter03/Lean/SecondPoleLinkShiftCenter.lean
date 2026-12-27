import SecondPoleLinkShiftSeven
import SecondPoleLinkColumnProject

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
noncomputable section
open TrivSqZeroExt
variable {K : Type} [Field K]

theorem shift_seven_extract (u p q a b d e x y z : DualNumber K)
    (ha : a.fst=0) (hb : b.fst=0) (hx : x.fst=0) (hy : y.snd=0)
    (hu : u=0-p+a*d+x*(q-b*a)+y*(z-a*e)) :
    p.snd-x.snd*q.fst= -u.snd+a.snd*d.fst+y.fst*(z.snd-a.snd*e.fst) := by
  rw [hu]
  simp only [snd_add,snd_sub,snd_zero,fst_sub,fst_mul,
    show ∀ a b : DualNumber K, (a*b).snd=a.fst*b.snd+a.snd*b.fst from fun _ _ => rfl,
    ha,hb,hx,hy,zero_mul,mul_zero,zero_add,sub_zero]
  ring

#print axioms shift_seven_extract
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


/-- The seventh low coefficient determines the remaining mixed column
after the large quadratic displacement. -/
theorem second_shift_seven (q : SecondActualPrime) (hq : secondGood q)
    (ha : secondV q secondOriginalEvenRow.a≤1)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (hf : secondV q secondOriginalEvenRow.f≤1)
    (hs : max 1 (secondV q secondOriginalEvenRow.t)<secondV q secondOriginalEvenRow.s) :
    let Y := secondOriginalDualTarget
    let T := sectionT Y secondOriginalDualRow
    let P := pOf Y T
    let Z := vOf Y T
    secondV q ((P.coeff 5).snd-(Z.coeff 5).snd*(P.coeff 8).fst)<1 := by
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
  let F := shiftForm T Z W P L (Y%ₘT) 7
  obtain ⟨hc,_,hr,_,hb,ht₂,_,_,_,hg,htg⟩ := second_shift_scales q hq ha hd hf hs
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
  have hAB : V A*V 1<1 := by rw [map_one,mul_one];exact hA'
  have hy : Centered Y 32 := by
    rw [show Y=secondOriginalDualTarget from rfl,←secondOriginalDual_target_eq]
    exact AffineB.F_top _
  have ht : SectionOK Y w T := sectionT_ok hy _
  have hb₁ : V u.b≤V 1 := hb.trans (map_one V).ge
  have hg₁ : V u.g≤V 1 := hg.le.trans (map_one V).ge
  let g := secondFiniteValGrade V (V A) (V 1) hA'.le
  have h7 : F.good g 7 ∧ F.row w.t w.c w.s w.r 0 0=0 := by
    have hh := second_shift_form q A 1 hA₀ one_ne_zero hA'.le hParam (map_one V).ge
      hA₁ hb₁ hd hA₂ hg₁ 7 (by decide)
    have h0 : L.coeff 7=0 := ht.L7
    refine ⟨hh.1,?_⟩
    have h' : F.row w.t w.c w.s w.r (L.coeff 7) 0=0 := hh.2
    rwa [h0] at h'
  obtain ⟨hO,hL,hD,_,hC,_,hV,_,hX,hZ⟩ := h7.1
  obtain ⟨hN,hXs,hU⟩ := shift_seven_coeff (T:=T) (P:=P) (L:=L) (O:=Y%ₘT)
    (v_top hy ht.cent) (w_top hy ht.cent)
  obtain ⟨_,_,_,_,_,_,hT',_,hC',hS,hR⟩ := second_original_colors
  have hrow := shift_seven_read F w.t w.c w.s w.r hT' hC' hS hR hN h7.2
  have hx : V (z.t*F.Xs.snd)<1 := by
    have he : F.Xs= -2*w.g := by
      have h : F.Xs= -2*L.coeff 5 := hXs
      have hl : L.coeff 5=w.g := ht.L5
      rwa [hl] at h
    rw [he,neg_mul,TrivSqZeroExt.snd_neg]
    change V (z.t* -(2*u.g+0*w.g.fst))<1
    rw [zero_mul,add_zero,map_mul,V.map_neg,map_mul,
      show V 2=1 from secondAdic_nat_unit q 2 (by decide),one_mul]
    exact (mul_le_mul (le_max_right 1 (V z.t)) (le_refl (V u.g)) zero_le zero_le).trans_lt htg
  have hvs : 1<V z.s := (le_max_left _ _).trans_lt hs
  have hts : V z.t<V z.s := (le_max_right _ _).trans_lt hs
  have htt : V z.t^2<V z.s :=
    (pow_le_pow_left₀ zero_le (le_max_right 1 (V z.t)) 2).trans_lt ht₂
  have hu := shift_seven_small V z.t z.c z.s u.r F.O.snd F.L.snd F.D.snd F.Cc.snd
    F.U.snd F.V.fst F.Xs.snd F.Xr.fst F.Z.fst hvs hts htt hc hr
    (le_trans hO.2 hAB.le) (le_trans hL.2 hAB.le) (le_trans hD.2 hAB.le)
    (le_trans hC.2 hAB.le) (le_trans hV.2 hA'.le) hx (le_trans hX.2 hA'.le) hZ.2 hrow
  obtain ⟨ht',_,hz',hp',_⟩ := second_undisplaced_grade q A 1 hA₀ one_ne_zero hA'.le
    hParam (map_one V).ge hA₁ hb₁ hd hA₂ hg₁
  have he := shift_seven_extract F.U (P.coeff 5) (P.coeff 8) (P.coeff 11) (T.coeff 9)
    (T.coeff 6) (T.coeff 8) (Z.coeff 5) (Z.coeff 6) (P.coeff 7)
    (hp' 11).1 (ht' 9).1 (hz' 5).1 (hz' 6).1 hU
  change V ((P.coeff 5).snd-(Z.coeff 5).snd*(P.coeff 8).fst)<1
  rw [he]
  have small (x y : PencilSource) (hx : V x<1) (hy : V y≤1) : V (x*y)<1 := by
    rw [map_mul];exact (mul_le_of_le_one_right zero_le hy).trans_lt hx
  have he' : V (P.coeff 11).snd<1 := lt_of_le_of_lt (hp' 11).2 hAB
  exact V.map_add_lt (V.map_add_lt (by rwa [V.map_neg])
    (small _ _ he' (le_trans (ht' 6).2 hA'.le)))
    (small _ _ (lt_of_le_of_lt (hz' 6).2 hA')
      (V.map_sub_le (le_trans (hp' 7).2 hAB.le) (small _ _ he' (ht' 8).2).le))

#print axioms second_shift_seven

end
end MultiplicationBudget.BReflection.Semilinear


import SecondPoleLinkPeakExtraFinalBounds
import SecondPoleLinkPeakFinalOriginal
import SecondPoleLinkPeakLowerProjection
import SecondPoleLinkPeakExtraFinalMixed
import SecondPoleLinkPeakUpperExit
import SecondPoleLinkPeakExtraCriticalProof
import SecondPoleLinkPeakSixMiddle
import SecondPoleLinkPeakPacketEnd
import SecondPoleLinkHighOnly

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insidePeakFinalExit1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insidePeakFinalExit2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insidePeakFinalExit3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insidePeakFinalExit4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insidePeakFinalExit5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insidePeakFinalExit6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insidePeakFinalExit7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insidePeakFinalExit8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insidePeakFinalExit9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R

namespace SecondWide
open SecondPole.Final

theorem slices {q : SecondActualPrime} (d : SecondWide q) (h : d.Valid) (m : secondSixBand q) :
    let v := secondV q
    Slice6 v d.μ (v d.A) (v d.B) secondUpperRaw preT preV preW preP preL preO ∧
    Slice5 v d.μ (v d.A) (v d.B) secondUpperRaw preT preV preW preP preL preO ∧
    Slice3 v d.μ (v d.A) (v d.B) secondUpperRaw preT preV preW preP preL preO := by
  obtain ⟨hy,hY,hT⟩ := second_upper_grade
  have h₀ := sectionT_ok hy secondOriginalDualRow
  have k := quotient_tail hy h₀ hY hT
  have l := Front.relation hy h₀ hY hT
  have r := d.rate h m
  have p := d.inputs h m
  exact ⟨slice6 k l r p,slice5 k l r p,slice3 k l r p⟩

#print axioms slices
variable {q : SecondActualPrime} (d : SecondWide q)
local notation "R" => secondDVR q
local notation "r" => IsLocalRing.residue R
local notation "i" => primeToField (secondIdeal q)

def detail (u : R) : Data PencilSource R :=
  let z := secondOriginalEvenRow
  ⟨d.μ,d.A,d.B,z.t,z.c,z.s,secondOriginalOddRow.r,trueParam*secondN,secondFiniteActualH1.snd,
    secondUpperRaw,d.p,d.l,d.a 0,d.b 0,d.a 1,d.b 1,d.a 2,d.b 2,d.b 3,d.b 4,d.b 6,d.b 5,u⟩

theorem detail_valid (h : d.Valid) (m : secondSixBand q)
    (u : R) (hu : i u=d.μ*secondFiniteActualH1.snd/(d.A*d.B)) :
    Final.Valid (secondV q) i (d.detail u) := by
  let z := secondOriginalEvenRow
  let v := secondV q
  have bound := d.upper_bounds h
  have hv : ∀ x, (∃ a, i a=x) ↔ v x≤1 := second_scalar_local_iff q
  change SixthMiddle v z.a z.d z.f z.t z.c z.s at m
  have tn := (_root_.map_ne_zero v).mp (zero_lt_one.trans m.pole).ne'
  have cn := (_root_.map_ne_zero v).mp ((zero_lt_one.trans m.pole).trans m.band.1).ne'
  obtain ⟨mn,an,bn,_,ep,eq,_,_,_,_,_,_,_,_,_,ea,_,eb,_⟩ := h
  refine ⟨fun a=>(hv _).mp ⟨a,rfl⟩,mn,an,bn,tn,cn,bound,ep,eq,ea 0,eb 0,ea 1,eb 1,
    ea 2,eb 2,eb 3,eb 4,?_,eb 5,hu⟩
  change i (d.b 6)=d.μ*(3*secondUpperRaw.e)/d.A/d.B
  rw [←second_upper_eta]
  exact eb 6

theorem mixed_read :
    2*preL 3+preP 11-2*preW 1*preL 6-2*preW 2*preL 5=2*secondFiniteActualH1.snd := by
  let Y := secondOriginalDualTarget
  let T := sectionT Y secondOriginalDualRow
  let L := Window.read (lOf Y T)
  let P := Window.read (pOf Y T)
  let W := Window.read (wOf Y T)
  let J := secondFiniteActualH1.snd
  obtain ⟨hy,hY,hT⟩ := second_upper_grade
  have ht : SectionOK Y secondOriginalDualRow T := sectionT_ok hy _
  obtain ⟨hV,_,hW,_⟩ := finite_high_graded_div (secondDualGrade (fractionSign P31)) hy ht.cent hY hT
  have j : 2*L 3+P 11-2*W 1*L 6-2*W 2*L 5=2*J := by
    have a := (second_dual_heads (hW 2).1 (hW 1).1 (hV 6).1 (hV 5).1).2.2.2.2.2.1
    change (tenJ (wOf Y T) (pOf Y T) (lOf Y T)).snd=2*J at a
    have z1 : ((wOf Y T).coeff 1).fst=0 := (hW 1).1
    have z2 : ((wOf Y T).coeff 2).snd=0 := (hW 2).1
    rw [tenJ] at a
    change 2*L 3+0*((lOf Y T).coeff 3).fst+P 11-
      (2*((wOf Y T).coeff 1).fst*((lOf Y T).coeff 6).snd+
        (2*W 1+0*((wOf Y T).coeff 1).fst)*L 6)-
      (2*W 2*L 5+(2*((wOf Y T).coeff 2).snd+0*W 2)*((lOf Y T).coeff 5).fst)=2*J at a
    rw [z1,z2] at a
    linear_combination a
  exact j

/-- Derivation of all seven low equations at an original odd place.
There is no assumption that the shifted rows have a prescribed rank. -/
theorem lower (h : d.Valid) (m : secondSixBand q) : d.Lower := by
  let v := secondV q
  have hi := primeToField_injective (secondIdeal q)
  have hv : ∀ x, (∃ a, i a=x) ↔ v x≤1 := second_scalar_local_iff q
  obtain ⟨u,hu,hj⟩ := d.slope h
  have good := d.detail_valid h m u hu
  have src : SecondPole.Upper.Source secondUpperRaw preY preT preV preW preP preL := second_upper_source
  obtain ⟨b6,b5,b3⟩ := d.slices h m
  obtain ⟨e6,e5,e3⟩ := residual_rows
  have b : r (equation6 (d.detail u))=0 :=
    strict_zero v i hi hv _ (six_tiny good src b6 e6)
  have a : r (equation5 (d.detail u))=0 :=
    strict_zero v i hi hv _ (five_tiny good src b5 e5)
  have c : r (equation3 (d.detail u))=0 :=
    strict_zero v i hi hv _ (three_tiny good src b3 e3 rfl mixed_read)
  simp only [equation6,equation5,equation3,detail,map_sub,map_add,map_mul,map_neg,map_pow,
    map_ofNat,hj] at a b c
  obtain ⟨f,g⟩ := d.row56 h m
  refine ⟨d.row4 h m,f,g,d.row7 h m,?_,b,?_⟩
  · linear_combination a/3
  linear_combination c/3

theorem central (h : d.Valid) (m : secondSixBand q) : d.Center :=
  d.critical_of_lower h (d.lower h m)

#print axioms detail
#print axioms detail_valid
#print axioms mixed_read
#print axioms lower
#print axioms central
end SecondWide



end
end MultiplicationBudget.BReflection.Semilinear


namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insidePeakCriticalEnd1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insidePeakCriticalEnd2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insidePeakCriticalEnd3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insidePeakCriticalEnd4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insidePeakCriticalEnd5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insidePeakCriticalEnd6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insidePeakCriticalEnd7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insidePeakCriticalEnd8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insidePeakCriticalEnd9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R

namespace SecondWide
variable {q : SecondActualPrime} (d : SecondWide q)
local notation "R" => secondDVR q
local notation "ρ" => IsLocalRing.residue R
local notation "i" => primeToField (secondIdeal q)

theorem narrow (h : d.Valid) (k : d.Center) (m : secondSixBand q) :
    let v := secondV q
    let z := secondOriginalEvenRow
    Critical.Narrow v (v d.μ) (v d.A) (v z.f) secondUpperRaw := by
  let v := secondV q
  let z := secondOriginalEvenRow
  obtain ⟨_,af,_,sa,mb,bal,_⟩ := d.critical_values h k m
  have e := d.upper_bounds h
  change SixthMiddle v z.a z.d z.f z.t z.c z.s at m
  have p : 0<v d.μ := e.posB.trans_eq mb
  have g : v secondUpperRaw.g≤1 := by
    apply (mul_le_mul_iff_right₀ p).mp
    rw [mul_one,←map_mul,←mb]
    exact e.g
  have size : v secondUpperRaw.e≤v d.A := by
    apply (mul_le_mul_iff_right₀ p).mp
    rw [←map_mul,mul_comm (v d.μ),←mb]
    exact e.e
  have ordinary : v z.d<v z.f := by
    by_contra! u
    have a := (pow_le_pow_left₀ zero_le u 3).trans m.high.2.2
    rw [pow_succ (v z.f) 2] at a
    exact (lt_mul_of_one_lt_right (pow_pos (zero_lt_one.trans m.high.1) 2) m.high.1).not_ge a
  refine ⟨e.mu,sa,p,m.high.1,af,rfl,e.a,e.b.trans_eq mb,?_,ordinary,g,size,e.label,e.scalar⟩
  change v trueParam=_
  rw [bal,af,sq]
  ac_rfl

theorem center_sizes (h : d.Valid) (k : d.Center) (m : secondSixBand q) :
    let v := secondV q
    let z := secondOriginalEvenRow
    let u := secondOriginalOddRow
    v (d.μ*z.x)<1 ∧ v (d.μ*u.r)≤1 ∧ v (d.μ^2*z.s)=v d.A ∧
      v (d.μ^2*z.t)=1 ∧ v secondFiniteActualH.snd=v d.μ*v d.A ∧
      v secondFiniteActualH1.snd<v d.A := by
  let v := secondV q
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  have hi := primeToField_injective (secondIdeal q)
  have hv : ∀ x, (∃ a,i a=x) ↔ v x≤1 := second_scalar_local_iff q
  have unit (t : R) := residue_unit v i hi hv t
  have tiny (t : R) (k : ρ t=0) : v (i t)<1 :=
    lt_of_le_of_ne ((hv _).mp ⟨t,rfl⟩) (fun e=>((unit t).mpr e) k)
  obtain ⟨eq,af,_,_,mb,_,tc,_⟩ := d.critical_values h k m
  have n := d.narrow h k m
  obtain ⟨J,j,j'⟩ := d.slope h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ea,_,eb,_⟩ := h
  obtain ⟨_,_,_,a,_,_,_,_,_,⟨X,_,eX,_,x₀,_⟩,_⟩ := k
  have hX := tiny _ x₀
  rw [eX] at hX
  have hr : v (d.μ*u.r)≤1 := by
    have b : i (d.b 2)=d.μ*(z.c/z.t^2)*u.r/d.B := eb 2
    have bound := (hv _).mp ⟨d.b 2,rfl⟩
    rw [b,←eq,map_div₀,mb,div_le_one₀ n.p,mul_assoc,map_mul] at bound
    exact (mul_le_mul_iff_right₀ n.p).mp (bound.trans_eq (mul_one _).symm)
  change SixthMiddle v z.a z.d z.f z.t z.c z.s at m
  have hs : v (d.μ^2*z.s)=v d.A := by
    rw [sq,mul_assoc,eq,map_mul,m.normalized_s,af,eq]
  have nt := (_root_.map_ne_zero v).mp (zero_lt_one.trans m.pole).ne'
  have eq₀ : v (d.μ^2*z.t)=1 := by
    rw [eq,show (z.c/z.t^2)^2*z.t=z.c^2/z.t^3 by field_simp,
      map_div₀,map_pow,map_pow,←tc,div_self (pow_ne_zero _ ((_root_.map_ne_zero v).mpr nt))]
  have ha := tiny _ a
  rw [show i (d.a 0)=actualSecondShiftedA/d.A from ea 0,map_div₀,div_lt_one₀ n.ap] at ha
  have hH : v secondFiniteActualH.snd=v d.μ*v d.A := by
    have zt : v (trueParam*secondN)=v d.μ*v d.A := by
      rw [map_mul,(second_intermediate_units q).1,mul_one,mul_comm]
      exact n.rate
    have yt : v (120*actualSecondShiftedA*secondFiniteShiftedB)<v d.μ*v d.A := by
      rw [map_mul,map_mul,show v 120=1 by simpa using n.nat 120 (by decide),one_mul,mul_comm]
      exact (mul_le_mul_of_nonneg_right n.beta zero_le).trans_lt (mul_lt_mul_of_pos_left ha n.p)
    rw [second_normal_top,v.map_add_eq_of_lt_right (yt.trans_eq zt.symm),zt]
  have jy : ρ J=0 := by rw [j',a];ring
  have jt := tiny _ jy
  rw [j,map_div₀,map_mul v d.A d.B,mb,div_lt_one₀ (mul_pos n.ap n.p),map_mul,mul_comm (v d.A)] at jt
  exact ⟨hX,hr,hs,eq₀,hH,(mul_lt_mul_iff_right₀ n.p).mp jt⟩

#print axioms narrow
#print axioms center_sizes
end SecondWide


namespace SecondWide
variable {q : SecondActualPrime} (d : SecondWide q)
local notation "R" => secondDVR q
local notation "ρ" => IsLocalRing.residue R
local notation "i" => primeToField (secondIdeal q)

/-- A direct estimate in the original field. The critical sizes force
the two scaled displacements and X below the scale of μ f. The odd
reciprocal constant then has strictly greater value than all its
other terms. No uniformizer in an extension field is required. -/
theorem impossible (h : d.Valid) (m : secondSixBand q) : False := by
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let v := secondV q
  let Y := secondOriginalDualTarget
  let w := secondOriginalDualRow
  let T := sectionT Y w
  let O := Window.read (Y%ₘT)
  let W := Window.read (wOf Y T)
  let V := Window.read (vOf Y T)
  let P := Window.read (pOf Y T)
  let H := secondFiniteActualH0.snd
  obtain ⟨hy,hY,hT⟩ := second_upper_grade
  have ht : SectionOK Y w T := sectionT_ok hy _
  obtain ⟨hV,hP,hW,_⟩ := finite_high_graded_div (secondDualGrade (fractionSign P31)) hy ht.cent hY hT
  obtain ⟨_,_,_,_,_,_,etc,_,ecc,esc,erc⟩ := second_original_colors
  obtain ⟨raw1,raw2⟩ := Front.raw_pair hy ht hY hT etc ecc esc erc
    (second_actual_low_vanish 10 (by decide)) (second_actual_low_vanish 9 (by decide))
  have ce : P 7-P 11*V 4=H := by
    have h' := (second_dual_heads (hW 2).1 (hW 1).1 (hV 6).1 (hV 5).1).2.2.2.2.2.2.1
    have e0 : ((pOf Y T).coeff 11).fst=0 := (hP 11).1
    rw [show H=secondFiniteActualH0.snd from rfl,←h']
    change P 7-P 11*V 4=P 7-(((pOf Y T).coeff 11).fst*((vOf Y T).coeff 4).snd+P 11*V 4)
    rw [e0,zero_mul,zero_add]
  have x : SecondPole.Upper.Source secondUpperRaw preY preT preV preW preP preL := second_upper_source
  obtain ⟨_,odd⟩ := Front.clean_pair (O:=O) x z.t z.c z.s u.r H ce raw1 raw2
  have four := second_fourth_exact
  have c := d.central h m
  have n := d.narrow h c m
  obtain ⟨eμ,_,_,_,eb,_⟩ := d.critical_values h c m
  obtain ⟨hx,hr,hs,ht₀,hH,hJ⟩ := d.center_sizes h c m
  have b := d.upper_bounds h
  change SecondPole.Upper.Bounds v d.μ (v d.A) (v d.B) secondUpperRaw at b
  rw [eb] at b
  have m₀ : SixthMiddle v z.a z.d z.f z.t z.c z.s := m
  have nt := (_root_.map_ne_zero v).mp (zero_lt_one.trans m₀.pole).ne'
  have t : v (preT 10)^3<v z.f := by
    change v (Window.read T 10)^3<v z.f
    rw [Window.read,ht.a]
    exact m₀.high.2.1
  have y : v (secondTrueY 29)=1 := secondAdic_trueLabels_unit q 29
  have labels (j : ℕ) (hj : j≤30) : v (preY j)≤1 := by
    let u : Fin 31 := ⟨j,by omega⟩
    have s : Y.coeff j=secondDualTargetLabels secondOriginalTargetLabels u := by
      change Y.coeff u.val=_
      simp only [Y,secondOriginalDualTarget,NormalB.target,coeff_add,coeff_X_pow,
        NormalB.series_get,show ¬u.val=32 by omega,ite_false,zero_add]
    have r : preY j=secondOriginalTargetLabels u := by
      change Window.read Y j=_
      rw [Window.read,s]
      change (if u.val%2=0 then _ else _)=_
      unfold secondDualTargetLabels
      by_cases heq : u.val%2=0 <;> simp [heq]
    rw [r,secondV,secondAdic_target_exact]
    exact pow_le_one₀ zero_le (secondAdic_trueParam_small q).le
  have ec : d.μ*z.t^2=z.c := by rw [eμ,div_mul_cancel₀ _ (pow_ne_zero 2 nt)]
  exact Critical.no_lift v (v d.A) (v z.f) secondUpperRaw d.μ z.t z.s u.r z.x z.u
    secondFiniteActualH.snd H secondFiniteActualH1.snd preY preT preV preW preP preL
    (Window.read (Y/ₘT)) preO n x (Front.relation hy ht hY hT) b labels t m₀.high.2.2 y
    (second_intermediate_units q).2.2 hx hr hs ht₀ second_upper_eta hH hJ
    secondFiniteActual_high_zero second_wide_constant
    (by rw [ec];exact four) (by rw [ec];exact odd)
    second_upper_original.1 second_upper_original.2

#print axioms impossible
end SecondWide

end
end MultiplicationBudget.BReflection.Semilinear


namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insidePeakSixComplete1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insidePeakSixComplete2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insidePeakSixComplete3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insidePeakSixComplete4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insidePeakSixComplete5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insidePeakSixComplete6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insidePeakSixComplete7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insidePeakSixComplete8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insidePeakSixComplete9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


theorem second_no_six_band (q : SecondActualPrime) (hq : secondGood q) (m : secondSixBand q) :
    False := by
  obtain ⟨d,w⟩ := second_wide_exists q hq m
  exact d.impossible w m

theorem second_no_six_peak (q : SecondActualPrime) (hq : secondGood q)
    (ho : Odd (secondInertia q)) : ¬secondSixPeak q :=
  fun h=>second_no_six_band q hq (second_six_band (second_six_middle q ho h))

open scoped Classical in
theorem second_six_residual_empty (ι : Fintype SecondActualPrime) :
    (secondOddPoles ι).filter secondSixPeak=∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro q hq
  obtain ⟨hp,hs⟩ := Finset.mem_filter.mp hq
  obtain ⟨⟨h,_⟩,ho⟩ := (mem_secondOddPoles ι q).mp hp
  exact second_no_six_peak q h ho hs

open scoped Classical in
theorem I₂_mod_without_six (ι : Fintype SecondActualPrime) :
    let S := secondOddPoles ι
    I₂ ι % 2=((S.filter secondLowPeak).card+(S.filter secondTenPeak).card+
      (S.filter secondEightPeak).card)%2 := by
  have h := I₂_mod_four_regions ι
  dsimp only at h
  rw [second_six_residual_empty,Finset.card_empty,add_zero] at h
  exact h

#print axioms second_no_six_band
#print axioms second_no_six_peak
#print axioms second_six_residual_empty
#print axioms I₂_mod_without_six

end
end MultiplicationBudget.BReflection.Semilinear


namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insidePeakEnd1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insidePeakEnd2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insidePeakEnd3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insidePeakEnd4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insidePeakEnd5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insidePeakEnd6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insidePeakEnd7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insidePeakEnd8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insidePeakEnd9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


theorem second_low_odd_empty (ι : Fintype SecondActualPrime) :
    ∀ q ∈ secondOddPoles ι, ¬secondLowPeak q := by
  intro q h
  obtain ⟨⟨hq,hpole⟩,ho⟩ := (mem_secondOddPoles ι q).mp h
  exact (second_high_pole_iff q hq ho).mp hpole

open scoped Classical in
theorem I₂_mod_three_regions (ι : Fintype SecondActualPrime) :
    let S := secondOddPoles ι
    I₂ ι % 2=((S.filter secondTenPeak).card+(S.filter secondSixPeak).card+
      (S.filter secondEightPeak).card)%2 := by
  have empty : (secondOddPoles ι).filter secondLowPeak=∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro q hq
    exact second_low_odd_empty ι q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2
  dsimp only
  have h := I₂_mod_four_regions ι
  dsimp only at h
  rw [empty,Finset.card_empty,zero_add] at h
  exact h

/-- Every odd total produces an original place and one of the three
scaled systems. Only the two radical choices use an algebraic closure.
The inertia and ramification conditions stay on the original place. -/
theorem I₂_peak_witness (ι : Fintype SecondActualPrime) (h : Odd (I₂ ι)) :
    let Ω := AlgebraicClosure PencilSource
    let f := algebraMap PencilSource Ω
    ∃ q : SecondActualPrime, secondGood q ∧ Odd (secondRamification q) ∧
      Odd (secondInertia q) ∧
      ((secondTenPeak q ∧
        (let A := secondOriginalEvenRow.a⁻¹
         secondV q A<1 ∧ ∃ B, B≠0 ∧ secondV q A≤secondV q B ∧
           PeakData (secondV q) (secondPeakLabels A B) (secondPeakInput A B) ∧
           (secondPeakInput A B).a.fst=1)) ∨
       (∃ (U : ValuationSubring Ω) (A B : Ω), PeakOver (secondV q) f U.valuation ∧
         A≠0 ∧ U.valuation A<1 ∧ B≠0 ∧ U.valuation A≤U.valuation B ∧
         PeakData U.valuation (secondPeakTargetAt f A B) (secondPeakInputAt f A B) ∧
         U.valuation (secondPeakInputAt f A B).a.fst<1 ∧
         ((secondSixPeak q ∧ A^3=(f secondOriginalEvenRow.f)⁻¹ ∧
           (secondPeakInputAt f A B).f.fst=1 ∧
           (U.valuation (secondPeakInputAt f A B).t.fst≤1 →
             U.valuation (secondPeakInputAt f A B).s.fst≤1)) ∨
          (secondEightPeak q ∧ A^2=(f secondOriginalEvenRow.d)⁻¹ ∧
            (secondPeakInputAt f A B).d.fst=1 ∧
            U.valuation (secondPeakInputAt f A B).f.fst<1)))) := by
  let Ω := AlgebraicClosure PencilSource
  let f := algebraMap PencilSource Ω
  obtain ⟨q,hp,hr,ho⟩ := I₂_odd_witness ι h
  have hl := second_low_odd_empty ι q ((mem_secondOddPoles ι q).mpr ⟨hp,ho⟩)
  refine ⟨q,hp.1,hr,ho,?_⟩
  rcases (second_growth_exact q).mp hl with ht|hs|he
  · exact Or.inl ⟨ht,second_peak_tenth q ht⟩
  · obtain ⟨U,A,B,hu,ha,h₀,h₁,h₂,h₃,H,ha',hf,hL⟩ := second_peak_sixth f q hs
    exact Or.inr ⟨U,A,B,hu,h₀,h₁,h₂,h₃,H,ha',Or.inl ⟨hs,ha,hf,hL⟩⟩
  obtain ⟨U,A,B,hu,ha,h₀,h₁,h₂,h₃,H,ha',hd,hf⟩ := second_peak_eighth f q he
  exact Or.inr ⟨U,A,B,hu,h₀,h₁,h₂,h₃,H,ha',Or.inr ⟨he,ha,hd,hf⟩⟩

#print axioms second_low_odd_empty
#print axioms I₂_mod_three_regions
#print axioms I₂_peak_witness

end
end MultiplicationBudget.BReflection.Semilinear


namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insidePeakTwo1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insidePeakTwo2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insidePeakTwo3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insidePeakTwo4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insidePeakTwo5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insidePeakTwo6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insidePeakTwo7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insidePeakTwo8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insidePeakTwo9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


open scoped Classical in
theorem I₂_mod_ten_eight (ι : Fintype SecondActualPrime) :
    let S := secondOddPoles ι
    I₂ ι % 2=((S.filter secondTenPeak).card+(S.filter secondEightPeak).card)%2 := by
  have h := I₂_mod_three_regions ι
  dsimp only at h
  rw [second_six_residual_empty,Finset.card_empty,add_zero] at h
  exact h

theorem I₂_peak_pair (ι : Fintype SecondActualPrime) (h : Odd (I₂ ι)) :
    ∃ q : SecondActualPrime, secondGood q ∧ Odd (secondRamification q) ∧
      Odd (secondInertia q) ∧ (secondTenPeak q ∨ secondEightPeak q) := by
  obtain ⟨q,hp,hr,ho⟩ := I₂_odd_witness ι h
  have hl := second_low_odd_empty ι q ((mem_secondOddPoles ι q).mpr ⟨hp,ho⟩)
  refine ⟨q,hp.1,hr,ho,?_⟩
  rcases (second_growth_exact q).mp hl with t|s|d
  · exact Or.inl t
  · exact (second_no_six_peak q hp.1 ho s).elim
  exact Or.inr d

#print axioms I₂_mod_ten_eight
#print axioms I₂_peak_pair

end
end MultiplicationBudget.BReflection.Semilinear

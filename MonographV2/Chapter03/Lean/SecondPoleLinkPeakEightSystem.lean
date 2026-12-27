import SecondPoleLinkPeakEightCapture
import SecondPoleLinkPeakExtraOcticNarrow
import SecondPoleLinkPeakLowerSeven
import SecondPoleLinkPeakFinalOriginal
import SecondPoleLinkPeakExtraOcticCast0
import SecondPoleLinkPeakExtraOcticCast1
import SecondPoleLinkPeakExtraOcticCast2

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance octicPeakEightLower1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance octicPeakEightLower2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance octicPeakEightLower3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance octicPeakEightLower4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance octicPeakEightLower5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance octicPeakEightLower6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance octicPeakEightLower7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance octicPeakEightLower8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance octicPeakEightLower9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


open SecondPole.Window SecondWide

theorem second_octic_quartic_ne : secondOriginalEvenRow.t≠0 := by
  have eq : (AffineB.twelfth secondOriginalDualSource).coeff 4=secondOriginalDualSource 3 := by
    norm_num [AffineB.twelfth,lin4,lin2,coeff_C,coeff_X,coeff_X_pow]
  change ((AffineB.twelfth secondOriginalDualSource).coeff 4).fst≠0
  rw [eq]
  change (Polynomial.C (secondOriginalRawLabels 3)*X^(src₁ 3%2)).coeff 0≠0
  rw [show src₁ 3%2=0 by decide,pow_zero,mul_one,coeff_C_zero]
  rw [secondOriginalRawLabels,MultiplicationBudget.StagesB.scale,
    show src₂ 3%2=0 by decide,pow_zero,mul_one]
  intro h
  change algebraMap PolySource PencilSource (C (MvPolynomial.X 3 : P31))=0 at h
  have h' : C (MvPolynomial.X 3 : P31)=0 :=
    IsFractionRing.injective PolySource PencilSource (h.trans (map_zero _).symm)
  have k : (MvPolynomial.X 3 : P31)=0 := Polynomial.C_injective (h'.trans (map_zero _).symm)
  exact MvPolynomial.X_ne_zero (3 : Fin 31) k

theorem second_octic_lower :
    let z := secondOriginalEvenRow
    Sector.Lower preY preT preV preW preP preL preO z.t z.c z.s secondOriginalOddRow.r := by
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let Y := secondOriginalDualTarget
  let w := secondOriginalDualRow
  let T := sectionT Y w
  obtain ⟨hy,hY,hT⟩ := second_upper_grade
  have ht : SectionOK Y w T := sectionT_ok hy _
  obtain ⟨hV,hP,hW,_⟩ := finite_high_graded_div (secondDualGrade (fractionSign P31)) hy ht.cent hY hT
  obtain ⟨_,_,_,_,_,_,et,_,ec,es,er⟩ := second_original_colors
  obtain ⟨raw1,raw2⟩ := Front.raw_pair hy ht hY hT et ec es er
    (second_actual_low_vanish 10 (by decide)) (second_actual_low_vanish 9 (by decide))
  have ce : preP 7-preP 11*preV 4=secondFiniteActualH0.snd := by
    have h' := (second_dual_heads (hW 2).1 (hW 1).1 (hV 6).1 (hV 5).1).2.2.2.2.2.2.1
    have e0 : ((pOf Y T).coeff 11).fst=0 := (hP 11).1
    rw [←h']
    change preP 7-preP 11*preV 4=preP 7-(((pOf Y T).coeff 11).fst*((vOf Y T).coeff 4).snd+preP 11*preV 4)
    rw [e0,zero_mul,zero_add]
  have vanish : (Y%ₘdFactor T (wOf Y T) w.t w.c w.s w.r).coeff 7=0 := by
    have x : (secRsub Y w).coeff 7=0 := congrFun secondOriginalDual_rows_zero (7:Fin 11)
    rw [secRsub,coeff_sub,coeff_C_mul,finite_low_selected_C_coeff w 7 (by decide)] at x
    have k : (secV Y w).coeff 7=0 := (v_top hy ht.cent).prev (by decide)
    rw [k,mul_zero,sub_zero] at x
    exact x
  have a7 := Front.seven hy ht hY hT et ec es er second_octic_quartic_ne vanish
  obtain ⟨a8,a9,a10⟩ := residual_rows
  refine ⟨?_,raw1,raw2,?_,a8,a9,a10⟩
  · rw [Sector.raw4,ce]
    exact second_fourth_exact
  change Sector.raw5 preV preW preP preL preO z.t z.c z.s=0 at raw1
  change Sector.raw6 preT preV preW preP preL preO z.t z.c z.s u.r=0 at raw2
  rw [Sector.raw7,raw1,raw2,mul_zero,mul_zero,zero_div,sub_zero,sub_zero]
  exact a7

theorem OcticFrame.Valid.low {q : SecondActualPrime} {μ : PencilSource}
    {d : OcticFrame q} (h : d.Valid μ μ)
    (ht : secondV q (μ^2*secondOriginalEvenRow.t)≤1)
    {c₀ : PencilSource} (hc : secondV q (μ^3*c₀)≤1) :
    let v := secondV q
    let I := max (v d.A) (v trueParam)
    let J := max 1 (v d.B)
    let δ := Sector.speed (v μ) (v d.A)
    let z := secondOriginalEvenRow
    let P := Window.read (secondOriginalDualTarget/ₘsectionT secondOriginalDualTarget secondOriginalDualRow)
    Sector.Band v μ δ I J z.t c₀ z.s secondOriginalOddRow.r ∧
    Front.Relation preY preT P preO ∧ Final.Tail preT preV preP P := by
  obtain ⟨hy,hY,hT⟩ := second_upper_grade
  have ht' := sectionT_ok hy secondOriginalDualRow
  refine ⟨h.data.2.scale.band ht hc ?_ ?_,Front.relation hy ht' hY hT,
    Final.quotient_tail hy ht' hY hT⟩
  · rw [sq]
    exact (h.boundA 2).trans (le_max_left _ _)
  rw [sq]
  exact (h.boundB 2).trans (le_max_right _ _)

#print axioms second_octic_quartic_ne
#print axioms second_octic_lower
#print axioms OcticFrame.Valid.low

end
end MultiplicationBudget.BReflection.Semilinear


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 22000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {μ : K} {δ I J : Γ}
    {x : Upper.Raw K} {Y T V W P L Q O : ℕ→K}

variable {R : Type} [CommRing R] [IsLocalRing R] [CharZero K]
  (i : R →+* K) (hi : Function.Injective i) (hv : ∀ y, (∃ a, i a=y) ↔ v y≤1)
local notation "ρ" => IsLocalRing.residue R

include hi hv in
theorem specialize {A B t c s r : K} (ha : A≠0) (hb : B≠0)
    (k : Radius v μ (v A) (v B) x t c s r) (ab : δ*I*J≤v A*v B)
    (ai : v A≤I) (bj : v B≤J)
    (d : Lower Y T V W P L O t c s r) (a : Final.Tail T V P Q)
    (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L)
    (b : Band v μ δ I J t c s r)
    (w : Point R) (e : Point.map i w=sample x μ t c s r A B) :
    System (Point.map ρ w) := by
  constructor
  · rw [←map4]
    apply strict_zero v i hi hv
    rw [map4,e]
    exact limit4 ha hb k ab d l h b
  · rw [←map5]
    apply strict_zero v i hi hv
    rw [map5,e]
    exact limit5 ha hb k ab bj d l h b
  · rw [←map6]
    apply strict_zero v i hi hv
    rw [map6,e]
    exact limit6 ha hb k ab ai d l h b
  · rw [←map7]
    apply strict_zero v i hi hv
    rw [map7,e]
    exact limit7 ha hb k ab d l h b
  · rw [←map8]
    apply strict_zero v i hi hv
    rw [map8,e]
    exact limit8 ha hb k ab bj d a l h b
  · rw [←map9]
    apply strict_zero v i hi hv
    rw [map9,e]
    exact limit9 ha hb k ab ai d a l h b
  · rw [←map10]
    apply strict_zero v i hi hv
    rw [map10,e]
    exact limit10 ha hb k ab d a l h b

#print axioms specialize
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance octicPeakEightSystem1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance octicPeakEightSystem2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance octicPeakEightSystem3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance octicPeakEightSystem4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance octicPeakEightSystem5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance octicPeakEightSystem6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance octicPeakEightSystem7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance octicPeakEightSystem8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance octicPeakEightSystem9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


variable {q : SecondActualPrime} {μ : PencilSource} {d : OcticFrame q}

def OcticFrame.point (d : OcticFrame q) (t c D : secondDVR q) : Sector.Point (secondDVR q) :=
  ⟨d.a 0,d.b 0,d.a 1,d.b 1,d.a 2,d.b 2,t,c,d.b 5,d.b 6,d.b 3,d.b 4,d.a 3,D⟩

theorem OcticFrame.Valid.point (h : d.Valid μ μ)
    (t c D : secondDVR q)
    {t₀ : PencilSource} (ht : primeToField (secondIdeal q) t=μ^2*t₀)
    {c₀ : PencilSource} (hc : primeToField (secondIdeal q) c=μ^3*c₀)
    (hd : primeToField (secondIdeal q) D=μ*secondOriginalEvenRow.d) :
    let z := secondOriginalEvenRow
    Sector.Point.map (primeToField (secondIdeal q)) (d.point t c D)=
      Sector.sample secondUpperRaw μ t₀ c₀ z.s secondOriginalOddRow.r d.A d.B := by
  let i := primeToField (secondIdeal q)
  have na := h.na
  have nb := h.nb
  -- Write the three nontrivial divided entries in the order used by the frame.
  have n : i (d.b 5)=trueParam*secondN/(d.A*d.B) := by
    rw [show i (d.b 5)=trueParam*secondN/d.A/d.B from h.lower 5]
    field_simp
  have e : i (d.b 6)=μ*(3*secondUpperRaw.e)/(d.A*d.B) := by
    rw [←second_upper_eta]
    rw [show i (d.b 6)=μ*(secondOriginalEvenRow.x*secondFiniteActualH.snd)/d.A/d.B from h.lower 6]
    field_simp
  have s : i (d.a 2)=μ^2*secondOriginalEvenRow.s/d.A := by rw [sq];exact h.upper 2
  have r : i (d.b 2)=μ^2*secondOriginalOddRow.r/d.B := by rw [sq];exact h.lower 2
  dsimp only [Sector.Point.map,OcticFrame.point,Sector.sample]
  rw [ht,hc,hd,n,e,s,r,h.upper 0,h.upper 1,h.upper 3,h.lower 0,h.lower 1,h.lower 3,h.lower 4]
  rfl

theorem OcticFrame.Valid.system (h : d.Valid μ μ)
    (t c D : secondDVR q)
    (ht : primeToField (secondIdeal q) t=μ^2*secondOriginalEvenRow.t)
    (hc : primeToField (secondIdeal q) c=μ^3*secondOriginalEvenRow.c)
    (hd : primeToField (secondIdeal q) D=μ*secondOriginalEvenRow.d) :
    Sector.System (Sector.Point.map (IsLocalRing.residue (secondDVR q)) (d.point t c D)) := by
  let z := secondOriginalEvenRow
  let p := secondOriginalOddRow
  let v := secondV q
  let i := primeToField (secondIdeal q)
  have hi := primeToField_injective (secondIdeal q)
  have hv : ∀ x, (∃ a, i a=x) ↔ v x≤1 := second_scalar_local_iff q
  have bt := (hv _).mp ⟨t,ht⟩
  have bc := (hv _).mp ⟨c,hc⟩
  obtain ⟨b,l,a⟩ := h.low bt bc
  obtain ⟨ab,k⟩ := h.data
  have f : Sector.Radius v μ (v d.A) (v d.B) secondUpperRaw z.t z.c z.s p.r := by
    have ma : Sector.Margin (v μ) (v d.A) (v d.B) (v trueParam) :=
      ⟨pos_of_ne_zero ((_root_.map_ne_zero v).mpr h.na),pos_of_ne_zero ((_root_.map_ne_zero v).mpr h.nb),
        h.scale.less,h.small,secondAdic_trueParam_small q,h.param,h.aQ,h.bQ,h.bP⟩
    refine ⟨ma,k.scale.num,k.target,⟨h.boundA 0⟩,⟨h.boundB 0⟩,⟨h.boundA 1⟩,⟨h.boundB 1⟩,
      ⟨?_⟩,⟨?_⟩,⟨?_⟩,k.d,bt,bc⟩
    · rw [sq]
      exact h.boundA 2
    · rw [sq]
      exact h.boundB 2
    have e := h.mixed
    have three : v 3=1 := by simpa using secondAdic_nat_unit q 3 (by decide)
    rwa [second_upper_eta,mul_left_comm,map_mul,three,one_mul] at e
  exact Sector.specialize i hi hv h.na h.nb f ab (le_max_left _ _) (le_max_right _ _)
    second_octic_lower a l k b (d.point t c D) (h.point t c D ht hc hd)

#print axioms OcticFrame.point
#print axioms OcticFrame.Valid.point
#print axioms OcticFrame.Valid.system

end
end MultiplicationBudget.BReflection.Semilinear

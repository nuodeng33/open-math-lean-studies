import SecondPoleLinkPeakDispHigh

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB MultiplicationBudget.StagesB
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 480000
set_option maxRecDepth 28000

local instance localDispRead (T : Type) [CommRing T] [Algebra ℚ T] : Algebra ℚ (DualNumber T) :=
  secondDualRatAlgebra T

variable {E : Type} [Field E] [Algebra ℚ E]

/-- The selected rows depend only on the supplied section and two target
entries. Keeping the section abstract avoids reducing polynomial division
inside the coefficient projections. -/
theorem disp_high_at_selection (x : ℕ→E) (Y : (DualNumber (DualNumber E))[X])
    (w : RowInput (DualNumber (DualNumber E))) (e : DualNumber (DualNumber E))
    (a b : E) (hy : biActualY (finiteBiLabels x)=Y)
    (hw : biActualInput (finiteBiLabels x)=w)
    (ht : sectionT Y w=finiteLowT Y w e)
    (h29 : Y.coeff 29=finiteJetMonomial 29 a)
    (h30 : Y.coeff 30=finiteJetMonomial 30 b) :
    let k := fun i => finiteScalePick i (dispHighAt Y w e i)
    k 8=evalR 41 x dispSourceP ∧ k 6=evalR 41 x dispSourceB ∧
    k 5=evalR 41 x dispSourceD ∧
    k 3-algebraMap ℚ E (1/8)*(a*k 6+b*k 5)=evalR 41 x dispSourceC := by
  have h := disp_expr_high (finiteBiLabels x) (finiteBiLabels_first x) (finiteBiLabels_second x)
  dsimp only at h
  rw [hy,hw,ht] at h
  obtain ⟨hP,hB,hD,hC⟩ := h
  have hp := (congrArg (finiteScalePick 0) hP).trans (disp_expr_select_P x)
  have hb := (congrArg (finiteScalePick 2) hB).trans (disp_expr_select_B x)
  have hd := (congrArg (finiteScalePick 1) hD).trans (disp_expr_select_D x)
  have hh := (congrArg (finiteScalePick 3) hC).trans (disp_expr_select_C x)
  rw [h29,h30,disp_correct] at hh
  exact ⟨hp,hb,hd,hh⟩

#print axioms disp_high_at_selection

/-- After discarding the vanishing mixed input the table values are the
actual selected coefficients of the high polynomial. -/
theorem disp_high_values (y : Fin 31→E) (u : Fin 10→E) (hu : u 9=0) :
    let x := biChartAssignment y u 0 0
    let Y := NormalB.target (fun j => finiteJetMonomial j.val (y j))
    let P := dispHighAt Y (finiteLowRowJet u) (finiteJetMonomial 3 (u 9))
    let a := fun i => finiteScalePick i (P i)
    a 8=evalR 41 x dispSourceP ∧ a 6=evalR 41 x dispSourceB ∧
    a 5=evalR 41 x dispSourceD ∧
    a 3-algebraMap ℚ E (1/8)*(y 29*a 6+y 30*a 5)=evalR 41 x dispSourceC := by
  let x := biChartAssignment y u 0 0
  let Y := NormalB.target (fun j => finiteJetMonomial j.val (y j))
  let w := finiteLowRowJet u
  let T := sectionT Y w
  let z := finiteBiLabels x
  have hY : biActualY z=Y := by
    rw [show z=finiteBiLabels x from rfl,biNormalizedTarget]
    unfold x
    rw [biChartAssignment_labels]
  have hw : biActualInput z=w := by
    rw [show z=finiteBiLabels x from rfl,biNormalizedInput]
    unfold x
    rw [biChartAssignment_fields]
  have h29 : Y.coeff 29=finiteJetMonomial 29 (y 29) := by
    unfold Y
    rw [NormalB.target,coeff_add,coeff_X_pow,ite_eq_right (by decide : 29≠32),zero_add]
    exact NormalB.series_get _ (29:Fin 31)
  have h30 : Y.coeff 30=finiteJetMonomial 30 (y 30) := by
    unfold Y
    rw [NormalB.target,coeff_add,coeff_X_pow,ite_eq_right (by decide : 30≠32),zero_add]
    exact NormalB.series_get _ (30:Fin 31)
  have hz : finiteJetMonomial 3 (u 9)=(0:DualNumber (DualNumber E)) := by
    rw [hu]
    rfl
  have hT : finiteLowT Y w (finiteJetMonomial 3 (u 9))=T := by
    rw [hz,finiteLowT,half,mul_zero,neg_zero,map_zero,zero_mul,add_zero]
    rfl
  exact disp_high_at_selection x Y w (finiteJetMonomial 3 (u 9)) (y 29) (y 30)
    hY hw hT.symm h29 h30

#print axioms disp_high_values
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole


namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 270000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insideShiftLowRead1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insideShiftLowRead2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insideShiftLowRead3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insideShiftLowRead4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insideShiftLowRead5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insideShiftLowRead6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insideShiftLowRead7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insideShiftLowRead8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insideShiftLowRead9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


open MF25.ReflectionSixthPacket.RatJet

def secondDispChart (q : SecondActualPrime) (A B : PencilSource) :=
  biChartAssignment (secondDispY q A B) (secondDispW q A B) 0 0

def secondDispScalar (A B : PencilSource) (j : ℕ) :=
  dispCoord A B j (secondDispLow.coeff j)

theorem second_disp_low_read (q : SecondActualPrime) (A B : PencilSource) (h : DispBounds q A B) :
    let r := takeResidue (primeToField (secondIdeal q))
    let m := secondDispChart q A B
    let a := fun j=>r (secondDispScalar A B j)
    let y := secondDispY q A B
    (∀ j : ℕ, secondV q (secondDispScalar A B j)≤1) ∧
    a 11=evalR 41 m biProjectedRow3 ∧ a 10=evalR 41 m biProjectedRow4 ∧
    a 9=evalR 41 m biProjectedRow5 ∧
    a 7-1/4*(y 29*a 10+y 30*a 9)=evalR 41 m biProjectedRow6 ∧
    a 5=evalR 41 m biProjectedRow8 := by
  let m := secondDispChart q A B
  let r := takeResidue (primeToField (secondIdeal q))
  let a := fun j=>r (secondDispScalar A B j)
  let y := secondDispY q A B
  let w := secondDispW q A B
  let v := fun j=>finiteScalePick j ((secondDispLowJet q A B).coeff j)
  have hv (j : ℕ) : a j=v j := (second_disp_low q A B h j).2
  have h' := disp_cut_values y w
  dsimp only at h' ⊢
  refine ⟨fun j=>(second_disp_low q A B h j).1,?_,?_,?_,?_,?_⟩
  · exact (hv 11).trans h'.1
  · exact (hv 10).trans h'.2.1
  · exact (hv 9).trans h'.2.2.1
  · change a 7-1/4*(y 29*a 10+y 30*a 9)=evalR 41 m biProjectedRow6
    rw [hv,hv,hv,←show algebraMap ℚ (secondK q) (1/4)=1/4 by norm_num]
    exact h'.2.2.2.1
  exact (hv 5).trans h'.2.2.2.2

#print axioms secondDispChart
#print axioms secondDispScalar
#print axioms second_disp_low_read

end
end MultiplicationBudget.BReflection.Semilinear



namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 270000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insideShiftHighRead1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insideShiftHighRead2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insideShiftHighRead3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insideShiftHighRead4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insideShiftHighRead5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insideShiftHighRead6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insideShiftHighRead7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insideShiftHighRead8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insideShiftHighRead9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


open MF25.ReflectionSixthPacket.RatJet

def secondDispHiScalar (A B : PencilSource) (j : ℕ) :=
  dispCoord A B j (secondDispHigh j)

theorem second_disp_w9 (q : SecondActualPrime) (A B : PencilSource) (h : DispBounds q A B) :
    secondDispW q A B 9=0 := by
  let V := secondV q
  let ι := primeToField (secondIdeal q)
  have hi := primeToField_injective (secondIdeal q)
  have hv : ∀ x, (∃ a, ι a=x) ↔ V x≤1 := second_scalar_local_iff q
  have hp := pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr h.ha0)
  have hq := pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr h.hb0)
  change takeResidue ι (secondDispEta.snd/A/B)=0
  apply take_small V ι hi hv
  rw [div_div,map_div₀,map_mul]
  exact (div_lt_one₀ (mul_pos hp hq)).mpr h.e

theorem second_disp_high_read (q : SecondActualPrime) (A B : PencilSource) (h : DispBounds q A B) :
    let r := takeResidue (primeToField (secondIdeal q))
    let m := secondDispChart q A B
    let a := fun j=>r (secondDispHiScalar A B j)
    let y := secondDispY q A B
    (∀ j : ℕ, secondV q (secondDispHiScalar A B j)≤1) ∧
    a 8=evalR 41 m dispSourceP ∧ a 6=evalR 41 m dispSourceB ∧
    a 5=evalR 41 m dispSourceD ∧
    a 3-1/8*(y 29*a 6+y 30*a 5)=evalR 41 m dispSourceC := by
  let m := secondDispChart q A B
  let r := takeResidue (primeToField (secondIdeal q))
  let a := fun j=>r (secondDispHiScalar A B j)
  let y := secondDispY q A B
  let w := secondDispW q A B
  let v := fun j=>finiteScalePick j (secondDispHighJet q A B j)
  have hv (j : ℕ) : a j=v j := (second_disp_high_at q A B h j).2
  have h' := disp_high_values y w (second_disp_w9 q A B h)
  dsimp only at h' ⊢
  refine ⟨fun j=>(second_disp_high_at q A B h j).1,(hv 8).trans h'.1,
    (hv 6).trans h'.2.1,(hv 5).trans h'.2.2.1,?_⟩
  change a 3-1/8*(y 29*a 6+y 30*a 5)=evalR 41 m dispSourceC
  rw [hv,hv,hv,←show algebraMap ℚ (secondK q) (1/8)=1/8 by norm_num]
  exact h'.2.2.2

#print axioms secondDispHiScalar
#print axioms second_disp_w9
#print axioms second_disp_high_read

end
end MultiplicationBudget.BReflection.Semilinear

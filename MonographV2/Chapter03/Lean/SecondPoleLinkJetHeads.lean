import SecondFiniteBiJetRowConsumer
import SecondFiniteConstantProgram
import SecondFinitePivotCertificate
import SecondFiniteChartResidual
import SecondFiniteChartPacked004
import SecondFiniteChartPacked044

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MF25.ReflectionSixthPacket.RatJet
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000

local instance localRatJetLow (T : Type) [CommRing T] [Algebra ℚ T] : Algebra ℚ (DualNumber T) :=
  secondDualRatAlgebra T

variable {E : Type} [CommRing E] [Nontrivial E] [Algebra ℚ E]

def modelY (x : ℕ→E) :=
  NormalB.target (fun j => finiteJetMonomial j.val (biScalarLabels x j))

def modelLow (x : ℕ→E) :=
  finiteLowProgram (modelY x) (finiteLowRowJet (biScalarFields x))
    (finiteJetMonomial 3 (biScalarFields x 9))

def corr (Y P : (DualNumber (DualNumber E))[X]) (i j k : ℕ) (c : ℚ) :=
  P.coeff i-algebraMap ℚ (DualNumber (DualNumber E)) c*
    (Y.coeff 29*P.coeff j+Y.coeff 30*P.coeff k)

theorem projected_cuts (x : ℕ→E) :
    let P := modelLow x
    let Y := modelY x
    evalR 41 x biProjectedRow6=finiteScalePick 3 (corr Y P 7 10 9 (1/4)) ∧
    evalR 41 x biProjectedRow7=finiteScalePick 2 (P.coeff 6) ∧
    evalR 41 x biProjectedRow8=finiteScalePick 1 (P.coeff 5) ∧
    evalR 41 x biProjectedRow9=finiteScalePick 3 (corr Y P 3 6 5 (1/8)) := by
  let z := finiteBiLabels x
  let Y := biActualY z
  let P := finiteLowProgram Y (biActualInput z) (biActualE z)
  have hy : Y=modelY x := biNormalizedTarget x
  have hp : P=modelLow x := by
    unfold P
    rw [hy]
    unfold z
    rw [biNormalizedInput,biNormalizedE]
    rfl
  have hx₁ : (z 43)^2=0 := finiteBiLabels_first x
  have hx₂ : (z 44)^2=0 := finiteBiLabels_second x
  have h₃ := congrArg (finiteScalePick 3) (biActual_corrected3 z hx₁ hx₂)
  have h₄ := congrArg (finiteScalePick 2) (biActual_raw4 z hx₁ hx₂)
  have h₅ := congrArg (finiteScalePick 1) (biActual_raw5 z hx₁ hx₂)
  have h₆ := congrArg (finiteScalePick 3) (biActual_corrected6 z hx₁ hx₂)
  dsimp only
  rw [←hp,←hy]
  exact ⟨(biProjectedRow6_selected x).symm.trans h₃.symm,
    (biProjectedRow7_selected x).symm.trans h₄.symm,
    (biProjectedRow8_selected x).symm.trans h₅.symm,
    (biProjectedRow9_selected x).symm.trans h₆.symm⟩

theorem projected_slope_zero (x y : ℕ→E) (hY : biScalarLabels x=biScalarLabels y)
    (hz : ∀ i : Fin 7, finiteScalePick (finiteLowDegree i)
      ((modelLow x-modelLow y).coeff (finiteLowDegree i))=0) :
    evalR 41 x biProjectedRow6=evalR 41 y biProjectedRow6 ∧
    evalR 41 x biProjectedRow7=evalR 41 y biProjectedRow7 ∧
    evalR 41 x biProjectedRow8=evalR 41 y biProjectedRow8 ∧
    evalR 41 x biProjectedRow9=evalR 41 y biProjectedRow9 := by
  let P := modelLow x
  let Q := modelLow y
  let Y := modelY x
  have hy : modelY y=Y := by unfold Y modelY;rw [hY]
  have h29 : Y.coeff 29=finiteJetMonomial 29 (biScalarLabels x 29) := by
    unfold Y modelY
    rw [NormalB.target,coeff_add,coeff_X_pow,ite_eq_right (by decide : 29≠32),zero_add]
    exact NormalB.series_get _ (29:Fin 31)
  have h30 : Y.coeff 30=finiteJetMonomial 30 (biScalarLabels x 30) := by
    unfold Y modelY
    rw [NormalB.target,coeff_add,coeff_X_pow,ite_eq_right (by decide : 30≠32),zero_add]
    exact NormalB.series_get _ (30:Fin 31)
  have diff (i j k : ℕ) (c : ℚ)
      (hi : finiteScalePick 3 ((P-Q).coeff i)=0)
      (hj : finiteScalePick 2 ((P-Q).coeff j)=0)
      (hk : finiteScalePick 1 ((P-Q).coeff k)=0) :
      finiteScalePick 3 (corr Y P i j k c)=finiteScalePick 3 (corr Y Q i j k c) := by
    apply sub_eq_zero.mp
    rw [←finiteBiPick3_sub,show corr Y P i j k c-corr Y Q i j k c=corr Y (P-Q) i j k c by
      unfold corr
      rw [coeff_sub,coeff_sub,coeff_sub]
      ring,corr,h29,h30]
    exact finiteBi_original_correction _ _ _ _ _ _ hi hj hk
  obtain ⟨hx₃,hx₄,hx₅,hx₆⟩ := projected_cuts x
  obtain ⟨hy₃,hy₄,hy₅,hy₆⟩ := projected_cuts y
  rw [hx₃,hx₄,hx₅,hx₆,hy₃,hy₄,hy₅,hy₆,hy]
  refine ⟨diff _ _ _ _ (hz 3) (hz 1) (hz 2),?_,?_,diff _ _ _ _ (hz 6) (hz 4) (hz 5)⟩
  · have h : finiteScalePick 2 ((P-Q).coeff 6)=0 := hz 4
    rw [coeff_sub] at h
    exact sub_eq_zero.mp h
  have h : finiteScalePick 1 ((P-Q).coeff 5)=0 := hz 5
  rw [coeff_sub] at h
  exact sub_eq_zero.mp h

#print axioms modelY
#print axioms modelLow
#print axioms corr
#print axioms projected_cuts
#print axioms projected_slope_zero
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB MultiplicationBudget.StagesB
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
local instance localRatJetRead (T : Type) [CommRing T] [Algebra ℚ T] : Algebra ℚ (DualNumber T) :=
  secondDualRatAlgebra T


variable {E : Type} [CommRing E] [Nontrivial E] [Algebra ℚ E]
local notation "D" => DualNumber (DualNumber E)

def jetEntry (Y P : D[X]) (i : Fin 7) : D :=
  ![P.coeff 11,P.coeff 10,P.coeff 9,corr Y P 7 10 9 (1/4),
    P.coeff 6,P.coeff 5,corr Y P 3 6 5 (1/8)] i

def jetRead (Y P : D[X]) (i : Fin 7) :=
  finiteScalePick (finiteLowDegree i) (jetEntry Y P i)

def jetLowRP (i : Fin 7) : RP :=
  ![biProjectedRow3,biProjectedRow4,biProjectedRow5,biProjectedRow6,biProjectedRow7,
    biProjectedRow8,biProjectedRow9] i

omit [Nontrivial E] in
theorem jet_read_add (Y P Q : D[X]) (i : Fin 7) :
    jetRead Y (P+Q) i=jetRead Y P i+jetRead Y Q i := by
  have h : jetEntry Y (P+Q) i=jetEntry Y P i+jetEntry Y Q i := by
    fin_cases i
    · exact coeff_add P Q 11
    · exact coeff_add P Q 10
    · exact coeff_add P Q 9
    · change corr Y (P+Q) 7 10 9 (1/4)=corr Y P 7 10 9 (1/4)+corr Y Q 7 10 9 (1/4)
      simp only [corr,coeff_add]
      ring
    · exact coeff_add P Q 6
    · exact coeff_add P Q 5
    change corr Y (P+Q) 3 6 5 (1/8)=corr Y P 3 6 5 (1/8)+corr Y Q 3 6 5 (1/8)
    simp only [corr,coeff_add]
    ring
  unfold jetRead
  rw [h]
  fin_cases i <;> rfl

omit [Nontrivial E] in
theorem jet_read_sub (Y P Q : D[X]) (i : Fin 7) :
    jetRead Y (P-Q) i=jetRead Y P i-jetRead Y Q i := by
  apply eq_sub_iff_add_eq.mpr
  rw [←jet_read_add,sub_add_cancel]

omit [Nontrivial E] in
theorem jet_read_scale (Y P : D[X]) (a : E) (i : Fin 7) :
    jetRead Y (C (finiteBiScalar a)*P) i=a*jetRead Y P i := by
  let b := finiteBiScalar a
  have h : jetEntry Y (C b*P) i=b*jetEntry Y P i := by
    fin_cases i
    · exact coeff_C_mul (a:=b) (n:=11) P
    · exact coeff_C_mul (a:=b) (n:=10) P
    · exact coeff_C_mul (a:=b) (n:=9) P
    · change corr Y (C b*P) 7 10 9 (1/4)=b*corr Y P 7 10 9 (1/4)
      simp only [corr,coeff_C_mul]
      ring
    · exact coeff_C_mul (a:=b) (n:=6) P
    · exact coeff_C_mul (a:=b) (n:=5) P
    change corr Y (C b*P) 3 6 5 (1/8)=b*corr Y P 3 6 5 (1/8)
    simp only [corr,coeff_C_mul]
    ring
  unfold jetRead
  rw [h]
  have f2 (v : D) : finiteScalePick 2 (b*v)=a*finiteScalePick 2 v := by
    change a*v.fst.snd+0*v.fst.fst=a*v.fst.snd
    rw [zero_mul,add_zero]
  have f1 (v : D) : finiteScalePick 1 (b*v)=a*finiteScalePick 1 v := by
    change a*v.snd.fst+0*v.fst.fst=a*v.snd.fst
    rw [zero_mul,add_zero]
  fin_cases i
  · exact finiteBiPick3_scalar_mul a (P.coeff 11)
  · exact f2 (P.coeff 10)
  · exact f1 (P.coeff 9)
  · exact finiteBiPick3_scalar_mul a (corr Y P 7 10 9 (1/4))
  · exact f2 (P.coeff 6)
  · exact f1 (P.coeff 5)
  exact finiteBiPick3_scalar_mul a (corr Y P 3 6 5 (1/8))

omit [Nontrivial E] in
theorem jet_read_zero (y : Fin 31→E) (P : D[X])
    (hz : ∀ i : Fin 7, finiteScalePick (finiteLowDegree i) (P.coeff (finiteLowDegree i))=0)
    (i : Fin 7) :
    jetRead (NormalB.target (fun j => finiteJetMonomial j.val (y j))) P i=0 := by
  let Y := NormalB.target (fun j => finiteJetMonomial j.val (y j))
  have h29 : Y.coeff 29=finiteJetMonomial 29 (y 29) := by
    unfold Y
    rw [NormalB.target,coeff_add,coeff_X_pow,ite_eq_right (by decide : 29≠32),zero_add]
    exact NormalB.series_get _ (29:Fin 31)
  have h30 : Y.coeff 30=finiteJetMonomial 30 (y 30) := by
    unfold Y
    rw [NormalB.target,coeff_add,coeff_X_pow,ite_eq_right (by decide : 30≠32),zero_add]
    exact NormalB.series_get _ (30:Fin 31)
  fin_cases i
  · exact hz 0
  · exact hz 1
  · exact hz 2
  · change finiteScalePick 3 (corr Y P 7 10 9 (1/4))=0
    rw [corr,h29,h30]
    exact finiteBi_original_correction (y 29) (y 30) (1/4) (P.coeff 7) (P.coeff 10) (P.coeff 9) (hz 3) (hz 1) (hz 2)
  · exact hz 4
  · exact hz 5
  change finiteScalePick 3 (corr Y P 3 6 5 (1/8))=0
  rw [corr,h29,h30]
  exact finiteBi_original_correction (y 29) (y 30) (1/8) (P.coeff 3) (P.coeff 6) (P.coeff 5) (hz 6) (hz 4) (hz 5)

theorem jet_read_program (s : ℕ→E) (i : Fin 7) :
    jetRead (modelY s) (modelLow s) i=evalR 41 s (jetLowRP i) := by
  let z := finiteBiLabels s
  let P := finiteLowProgram (biActualY z) (biActualInput z) (biActualE z)
  have hp : P=modelLow s := by
    unfold P z
    rw [biNormalizedTarget,biNormalizedInput,biNormalizedE]
    rfl
  have hx₁ : (z 43)^2=0 := finiteBiLabels_first s
  have hx₂ : (z 44)^2=0 := finiteBiLabels_second s
  obtain ⟨h₃,h₄,h₅,h₆⟩ := projected_cuts s
  fin_cases i
  · rw [←hp]
    exact (congrArg (finiteScalePick 3) (biActual_raw0 z hx₁ hx₂)).trans (biProjectedRow3_selected s)
  · rw [←hp]
    exact (congrArg (finiteScalePick 2) (biActual_raw1 z hx₁ hx₂)).trans (biProjectedRow4_selected s)
  · rw [←hp]
    exact (congrArg (finiteScalePick 1) (biActual_raw2 z hx₁ hx₂)).trans (biProjectedRow5_selected s)
  · exact h₃.symm
  · exact h₄.symm
  · exact h₅.symm
  exact h₆.symm

#print axioms jetEntry
#print axioms jetRead
#print axioms jetLowRP
#print axioms jet_read_add
#print axioms jet_read_sub
#print axioms jet_read_scale
#print axioms jet_read_zero
#print axioms jet_read_program
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.QuarterRank
noncomputable section
variable {E : Type} [Field E] [Algebra ℚ E]

def ConstantHeads (x : ℕ→E) : Prop :=
  evalR 41 x chartPacked004Value0=0 ∧ evalR 41 x chartPacked044Value677=0 ∧
  evalR 41 x chartPacked044Value678=0 ∧ evalR 41 x chartPacked044Value679=0

#print axioms ConstantHeads
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

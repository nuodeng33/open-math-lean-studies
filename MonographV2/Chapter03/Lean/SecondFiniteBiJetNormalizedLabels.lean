import SecondFiniteBiChartScalarModel
import SecondFiniteBiJetLiteralInputs
import SecondFiniteBiJetExtract
import SecondFiniteProjectedData
namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.BRowBridge
noncomputable section
variable {E:Type} [CommRing E] [Nontrivial E] [Algebra ℚ E]
local instance (T:Type) [CommRing T] [Algebra ℚ T]:Algebra ℚ (DualNumber T):=secondDualRatAlgebra T
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
abbrev SecondBiE (E:Type):=DualNumber (DualNumber E)
omit [Nontrivial E] in
private theorem biRatMap (q:ℚ):algebraMap ℚ (SecondBiE E) q=finiteBiScalar (algebraMap ℚ E q):=
  congrArg (fun g:ℚ→+*SecondBiE E=>g q)
    (RingHom.ext_rat (algebraMap ℚ (SecondBiE E)) ((finiteBiScalar (E:=E)).comp (algebraMap ℚ E)))
omit [Nontrivial E] [Algebra ℚ E] in
private theorem biLabelScalarAt (x:ℕ→E) (j:ℕ) (h43:j≠43) (h44:j≠44):finiteBiLabels x j=finiteBiScalar (x j):=by
  simp [finiteBiLabels,h43,h44]
omit [Nontrivial E] [Algebra ℚ E] in
private theorem biLabelFirstAt (x:ℕ→E):finiteBiLabels x 43=finiteBiFirst:=rfl
omit [Nontrivial E] [Algebra ℚ E] in
private theorem biLabelSecondAt (x:ℕ→E):finiteBiLabels x 44=finiteBiSecond:=rfl
omit [Nontrivial E] in
private theorem biLabel0 (x:ℕ→E):biOriginalLabels (finiteBiLabels x) (0:Fin 31)=finiteJetMonomial 0 (biScalarLabels x (0:Fin 31)):=by
  change (algebraMap ℚ (SecondBiE E) (1/1)*(((finiteBiLabels x) 41)))=finiteJetMonomial 0 ((algebraMap ℚ E (1/1)*((x 41))))
  rw [finiteJetMonomial_bi]
  simp [finiteBiLabels]
omit [Nontrivial E] in
private theorem biLabel1 (x:ℕ→E):biOriginalLabels (finiteBiLabels x) (1:Fin 31)=finiteJetMonomial 1 (biScalarLabels x (1:Fin 31)):=by
  change (algebraMap ℚ (SecondBiE E) (1/1)*(((finiteBiLabels x) 21)*((finiteBiLabels x) 43)))=finiteJetMonomial 1 ((algebraMap ℚ E (1/1)*((x 21))))
  rw [finiteJetMonomial_bi]
  simp [finiteBiLabels]
omit [Nontrivial E] in
private theorem biLabel2 (x:ℕ→E):biOriginalLabels (finiteBiLabels x) (2:Fin 31)=finiteJetMonomial 2 (biScalarLabels x (2:Fin 31)):=by
  change (algebraMap ℚ (SecondBiE E) (1/1)*(((finiteBiLabels x) 22)*((finiteBiLabels x) 44)))=finiteJetMonomial 2 ((algebraMap ℚ E (1/1)*((x 22))))
  rw [finiteJetMonomial_bi]
  simp [finiteBiLabels]
omit [Nontrivial E] in
private theorem biLabel3 (x:ℕ→E):biOriginalLabels (finiteBiLabels x) (3:Fin 31)=finiteJetMonomial 3 (biScalarLabels x (3:Fin 31)):=by
  change (algebraMap ℚ (SecondBiE E) (1/1)*(((finiteBiLabels x) 23)*((finiteBiLabels x) 43)*((finiteBiLabels x) 44)))=finiteJetMonomial 3 ((algebraMap ℚ E (1/1)*((x 23))))
  rw [finiteJetMonomial_bi]
  simp [finiteBiLabels]
omit [Nontrivial E] in
private theorem biLabel4 (x:ℕ→E):biOriginalLabels (finiteBiLabels x) (4:Fin 31)=finiteJetMonomial 4 (biScalarLabels x (4:Fin 31)):=by
  change (algebraMap ℚ (SecondBiE E) (1/1)*(((finiteBiLabels x) 42)))=finiteJetMonomial 4 ((algebraMap ℚ E (1/1)*((x 42))))
  rw [finiteJetMonomial_bi]
  simp [finiteBiLabels]
omit [Nontrivial E] in
private theorem biLabel5 (x:ℕ→E):biOriginalLabels (finiteBiLabels x) (5:Fin 31)=finiteJetMonomial 5 (biScalarLabels x (5:Fin 31)):=by
  change (algebraMap ℚ (SecondBiE E) (1/1)*(((finiteBiLabels x) 25)*((finiteBiLabels x) 43)))=finiteJetMonomial 5 ((algebraMap ℚ E (1/1)*((x 25))))
  rw [finiteJetMonomial_bi]
  simp [finiteBiLabels]
omit [Nontrivial E] in
private theorem biLabel6 (x:ℕ→E):biOriginalLabels (finiteBiLabels x) (6:Fin 31)=finiteJetMonomial 6 (biScalarLabels x (6:Fin 31)):=by
  change (algebraMap ℚ (SecondBiE E) (1/1)*(((finiteBiLabels x) 26)*((finiteBiLabels x) 44)))=finiteJetMonomial 6 ((algebraMap ℚ E (1/1)*((x 26))))
  rw [finiteJetMonomial_bi]
  simp [finiteBiLabels]
omit [Nontrivial E] in
private theorem biLabel7 (x:ℕ→E):biOriginalLabels (finiteBiLabels x) (7:Fin 31)=finiteJetMonomial 7 (biScalarLabels x (7:Fin 31)):=by
  change (algebraMap ℚ (SecondBiE E) (1/1)*(((finiteBiLabels x) 27)*((finiteBiLabels x) 43)*((finiteBiLabels x) 44)))=finiteJetMonomial 7 ((algebraMap ℚ E (1/1)*((x 27))))
  rw [finiteJetMonomial_bi]
  simp [finiteBiLabels]
omit [Nontrivial E] in
private theorem biLabel8 (x:ℕ→E):biOriginalLabels (finiteBiLabels x) (8:Fin 31)=finiteJetMonomial 8 (biScalarLabels x (8:Fin 31)):=by
  change (algebraMap ℚ (SecondBiE E) (1/1)*(((finiteBiLabels x) 28)))=finiteJetMonomial 8 ((algebraMap ℚ E (1/1)*((x 28))))
  rw [finiteJetMonomial_bi]
  simp [finiteBiLabels]
omit [Nontrivial E] in
private theorem biLabel9 (x:ℕ→E):biOriginalLabels (finiteBiLabels x) (9:Fin 31)=finiteJetMonomial 9 (biScalarLabels x (9:Fin 31)):=by
  change (algebraMap ℚ (SecondBiE E) (1/1)*(((finiteBiLabels x) 29)*((finiteBiLabels x) 43)))=finiteJetMonomial 9 ((algebraMap ℚ E (1/1)*((x 29))))
  rw [finiteJetMonomial_bi]
  simp [finiteBiLabels]
omit [Nontrivial E] in
private theorem biLabel10 (x:ℕ→E):biOriginalLabels (finiteBiLabels x) (10:Fin 31)=finiteJetMonomial 10 (biScalarLabels x (10:Fin 31)):=by
  change (algebraMap ℚ (SecondBiE E) (1/1)*(((finiteBiLabels x) 30)*((finiteBiLabels x) 44)))=finiteJetMonomial 10 ((algebraMap ℚ E (1/1)*((x 30))))
  rw [finiteJetMonomial_bi]
  simp [finiteBiLabels]
omit [Nontrivial E] in
private theorem biLabel11 (x:ℕ→E):biOriginalLabels (finiteBiLabels x) (11:Fin 31)=finiteJetMonomial 11 (biScalarLabels x (11:Fin 31)):=by
  change (algebraMap ℚ (SecondBiE E) (1/1)*(((finiteBiLabels x) 31)*((finiteBiLabels x) 43)*((finiteBiLabels x) 44)))=finiteJetMonomial 11 ((algebraMap ℚ E (1/1)*((x 31))))
  rw [finiteJetMonomial_bi]
  simp [finiteBiLabels]
omit [Nontrivial E] in
private theorem biLabel12 (x:ℕ→E):biOriginalLabels (finiteBiLabels x) (12:Fin 31)=finiteJetMonomial 12 (biScalarLabels x (12:Fin 31)):=by
  change (algebraMap ℚ (SecondBiE E) (1/1)*(((finiteBiLabels x) 32)))=finiteJetMonomial 12 ((algebraMap ℚ E (1/1)*((x 32))))
  rw [finiteJetMonomial_bi]
  simp [finiteBiLabels]
omit [Nontrivial E] in
private theorem biLabel13 (x:ℕ→E):biOriginalLabels (finiteBiLabels x) (13:Fin 31)=finiteJetMonomial 13 (biScalarLabels x (13:Fin 31)):=by
  change (algebraMap ℚ (SecondBiE E) (1/1)*(((finiteBiLabels x) 33)*((finiteBiLabels x) 43)))=finiteJetMonomial 13 ((algebraMap ℚ E (1/1)*((x 33))))
  rw [finiteJetMonomial_bi]
  simp [finiteBiLabels]
omit [Nontrivial E] in
private theorem biLabel14 (x:ℕ→E):biOriginalLabels (finiteBiLabels x) (14:Fin 31)=finiteJetMonomial 14 (biScalarLabels x (14:Fin 31)):=by
  change (algebraMap ℚ (SecondBiE E) (1/1)*(((finiteBiLabels x) 34)*((finiteBiLabels x) 44)))=finiteJetMonomial 14 ((algebraMap ℚ E (1/1)*((x 34))))
  rw [finiteJetMonomial_bi]
  simp [finiteBiLabels]
omit [Nontrivial E] in
private theorem biLabel15 (x:ℕ→E):biOriginalLabels (finiteBiLabels x) (15:Fin 31)=finiteJetMonomial 15 (biScalarLabels x (15:Fin 31)):=by
  change (algebraMap ℚ (SecondBiE E) (1/1)*(((finiteBiLabels x) 35)*((finiteBiLabels x) 43)*((finiteBiLabels x) 44)))=finiteJetMonomial 15 ((algebraMap ℚ E (1/1)*((x 35))))
  rw [finiteJetMonomial_bi]
  simp [finiteBiLabels]
omit [Nontrivial E] in
private theorem biLabel16 (x:ℕ→E):biOriginalLabels (finiteBiLabels x) (16:Fin 31)=finiteJetMonomial 16 (biScalarLabels x (16:Fin 31)):=by
  change (algebraMap ℚ (SecondBiE E) (1/1)*(((finiteBiLabels x) 36)))=finiteJetMonomial 16 ((algebraMap ℚ E (1/1)*((x 36))))
  rw [finiteJetMonomial_bi]
  simp [finiteBiLabels]
omit [Nontrivial E] in
private theorem biLabel17 (x:ℕ→E):biOriginalLabels (finiteBiLabels x) (17:Fin 31)=finiteJetMonomial 17 (biScalarLabels x (17:Fin 31)):=by
  change (algebraMap ℚ (SecondBiE E) (1/1)*(((finiteBiLabels x) 37)*((finiteBiLabels x) 43)))=finiteJetMonomial 17 ((algebraMap ℚ E (1/1)*((x 37))))
  rw [finiteJetMonomial_bi]
  simp [finiteBiLabels]
omit [Nontrivial E] in
private theorem biLabel18 (x:ℕ→E):biOriginalLabels (finiteBiLabels x) (18:Fin 31)=finiteJetMonomial 18 (biScalarLabels x (18:Fin 31)):=by
  change (algebraMap ℚ (SecondBiE E) (1/1)*(((finiteBiLabels x) 38)*((finiteBiLabels x) 44)))=finiteJetMonomial 18 ((algebraMap ℚ E (1/1)*((x 38))))
  rw [finiteJetMonomial_bi]
  simp [finiteBiLabels]
omit [Nontrivial E] in
private theorem biLabel19 (x:ℕ→E):biOriginalLabels (finiteBiLabels x) (19:Fin 31)=finiteJetMonomial 19 (biScalarLabels x (19:Fin 31)):=by
  change (algebraMap ℚ (SecondBiE E) (1/1)*(((finiteBiLabels x) 39)*((finiteBiLabels x) 43)*((finiteBiLabels x) 44)))=finiteJetMonomial 19 ((algebraMap ℚ E (1/1)*((x 39))))
  rw [finiteJetMonomial_bi]
  simp [finiteBiLabels]
omit [Nontrivial E] in
private theorem biLabel20 (x:ℕ→E):biOriginalLabels (finiteBiLabels x) (20:Fin 31)=finiteJetMonomial 20 (biScalarLabels x (20:Fin 31)):=by
  change (algebraMap ℚ (SecondBiE E) (1/1)*(((finiteBiLabels x) 40)))=finiteJetMonomial 20 ((algebraMap ℚ E (1/1)*((x 40))))
  rw [finiteJetMonomial_bi]
  simp [finiteBiLabels]
omit [Nontrivial E] in
private theorem biLabel21 (x:ℕ→E):biOriginalLabels (finiteBiLabels x) (21:Fin 31)=finiteJetMonomial 21 (biScalarLabels x (21:Fin 31)):=by
  change (algebraMap ℚ (SecondBiE E) (1/1)*(((finiteBiLabels x) 19)*((finiteBiLabels x) 43)))=finiteJetMonomial 21 ((algebraMap ℚ E (1/1)*((x 19))))
  rw [finiteJetMonomial_bi]
  simp [finiteBiLabels]
omit [Nontrivial E] in
private theorem biLabel22 (x:ℕ→E):biOriginalLabels (finiteBiLabels x) (22:Fin 31)=finiteJetMonomial 22 (biScalarLabels x (22:Fin 31)):=by
  change (algebraMap ℚ (SecondBiE E) (1/1)*(((finiteBiLabels x) 18)*((finiteBiLabels x) 44)))=finiteJetMonomial 22 ((algebraMap ℚ E (1/1)*((x 18))))
  rw [finiteJetMonomial_bi]
  simp [finiteBiLabels]
omit [Nontrivial E] in
private theorem biLabel23 (x:ℕ→E):biOriginalLabels (finiteBiLabels x) (23:Fin 31)=finiteJetMonomial 23 (biScalarLabels x (23:Fin 31)):=by
  change (algebraMap ℚ (SecondBiE E) (1/1)*(((finiteBiLabels x) 16)*((finiteBiLabels x) 43)*((finiteBiLabels x) 44)))=finiteJetMonomial 23 ((algebraMap ℚ E (1/1)*((x 16))))
  rw [finiteJetMonomial_bi]
  simp [finiteBiLabels]
omit [Nontrivial E] in
private theorem biLabel24 (x:ℕ→E):biOriginalLabels (finiteBiLabels x) (24:Fin 31)=finiteJetMonomial 24 (biScalarLabels x (24:Fin 31)):=by
  change (algebraMap ℚ (SecondBiE E) (1/1)*(((finiteBiLabels x) 17)))=finiteJetMonomial 24 ((algebraMap ℚ E (1/1)*((x 17))))
  rw [finiteJetMonomial_bi]
  simp [finiteBiLabels]
omit [Nontrivial E] in
private theorem biLabel25 (x:ℕ→E):biOriginalLabels (finiteBiLabels x) (25:Fin 31)=finiteJetMonomial 25 (biScalarLabels x (25:Fin 31)):=by
  change (algebraMap ℚ (SecondBiE E) (1/1)*(((finiteBiLabels x) 14)*((finiteBiLabels x) 43)))=finiteJetMonomial 25 ((algebraMap ℚ E (1/1)*((x 14))))
  rw [finiteJetMonomial_bi]
  simp [finiteBiLabels]
omit [Nontrivial E] in
private theorem biLabel26 (x:ℕ→E):biOriginalLabels (finiteBiLabels x) (26:Fin 31)=finiteJetMonomial 26 (biScalarLabels x (26:Fin 31)):=by
  change (algebraMap ℚ (SecondBiE E) (1/1)*(((finiteBiLabels x) 15)*((finiteBiLabels x) 44)))=finiteJetMonomial 26 ((algebraMap ℚ E (1/1)*((x 15))))
  rw [finiteJetMonomial_bi]
  simp [finiteBiLabels]
omit [Nontrivial E] in
private theorem biLabel27 (x:ℕ→E):biOriginalLabels (finiteBiLabels x) (27:Fin 31)=finiteJetMonomial 27 (biScalarLabels x (27:Fin 31)):=by
  change (algebraMap ℚ (SecondBiE E) (7/8)*(((finiteBiLabels x) 10)*((finiteBiLabels x) 11)*((finiteBiLabels x) 43)*((finiteBiLabels x) 44))) + (algebraMap ℚ (SecondBiE E) (1/1)*(((finiteBiLabels x) 12)*((finiteBiLabels x) 43)*((finiteBiLabels x) 44)))=finiteJetMonomial 27 ((algebraMap ℚ E (7/8)*((x 10)*(x 11))) + (algebraMap ℚ E (1/1)*((x 12))))
  rw [finiteJetMonomial_bi]
  rw [biLabelScalarAt x 10 (by decide) (by decide),
    biLabelScalarAt x 11 (by decide) (by decide),
    biLabelScalarAt x 12 (by decide) (by decide),
    biLabelFirstAt x,
    biLabelSecondAt x,
    biRatMap (7/8),
    biRatMap (1/1)]
  simp only [map_add,map_mul]
  ring
omit [Nontrivial E] in
private theorem biLabel28 (x:ℕ→E):biOriginalLabels (finiteBiLabels x) (28:Fin 31)=finiteJetMonomial 28 (biScalarLabels x (28:Fin 31)):=by
  change (algebraMap ℚ (SecondBiE E) (1/1)*(((finiteBiLabels x) 13)))=finiteJetMonomial 28 ((algebraMap ℚ E (1/1)*((x 13))))
  rw [finiteJetMonomial_bi]
  simp [finiteBiLabels]
omit [Nontrivial E] in
private theorem biLabel29 (x:ℕ→E):biOriginalLabels (finiteBiLabels x) (29:Fin 31)=finiteJetMonomial 29 (biScalarLabels x (29:Fin 31)):=by
  change (algebraMap ℚ (SecondBiE E) (1/1)*(((finiteBiLabels x) 11)*((finiteBiLabels x) 43)))=finiteJetMonomial 29 ((algebraMap ℚ E (1/1)*((x 11))))
  rw [finiteJetMonomial_bi]
  simp [finiteBiLabels]
omit [Nontrivial E] in
private theorem biLabel30 (x:ℕ→E):biOriginalLabels (finiteBiLabels x) (30:Fin 31)=finiteJetMonomial 30 (biScalarLabels x (30:Fin 31)):=by
  change (algebraMap ℚ (SecondBiE E) (1/1)*(((finiteBiLabels x) 10)*((finiteBiLabels x) 44)))=finiteJetMonomial 30 ((algebraMap ℚ E (1/1)*((x 10))))
  rw [finiteJetMonomial_bi]
  simp [finiteBiLabels]
theorem biNormalizedTarget (x:ℕ→E):biActualY (finiteBiLabels x)=NormalB.target (fun j=>finiteJetMonomial j.val (biScalarLabels x j)):=by
  rw [bi_actual_target_literal]
  congr 1
  funext j
  fin_cases j
  · exact biLabel0 x
  · exact biLabel1 x
  · exact biLabel2 x
  · exact biLabel3 x
  · exact biLabel4 x
  · exact biLabel5 x
  · exact biLabel6 x
  · exact biLabel7 x
  · exact biLabel8 x
  · exact biLabel9 x
  · exact biLabel10 x
  · exact biLabel11 x
  · exact biLabel12 x
  · exact biLabel13 x
  · exact biLabel14 x
  · exact biLabel15 x
  · exact biLabel16 x
  · exact biLabel17 x
  · exact biLabel18 x
  · exact biLabel19 x
  · exact biLabel20 x
  · exact biLabel21 x
  · exact biLabel22 x
  · exact biLabel23 x
  · exact biLabel24 x
  · exact biLabel25 x
  · exact biLabel26 x
  · exact biLabel27 x
  · exact biLabel28 x
  · exact biLabel29 x
  · exact biLabel30 x
private theorem biField0 (x:ℕ→E):(biActualInput (finiteBiLabels x)).a=finiteJetMonomial 10 (biScalarFields x (0:Fin 10)):=by
  rw [bi_actual_field_a]
  change (algebraMap ℚ (SecondBiE E) (1/1)*(((finiteBiLabels x) 0)*((finiteBiLabels x) 44))) + (algebraMap ℚ (SecondBiE E) (3/8)*(((finiteBiLabels x) 10)*((finiteBiLabels x) 44)))=finiteJetMonomial 10 ((algebraMap ℚ E (1/1)*((x 0))) + (algebraMap ℚ E (3/8)*((x 10))))
  rw [finiteJetMonomial_bi]
  rw [biLabelScalarAt x 0 (by decide) (by decide),
    biLabelScalarAt x 10 (by decide) (by decide),
    biLabelSecondAt x,
    biRatMap (1/1),
    biRatMap (3/8)]
  rw [show 10%2=0 by decide,show 10/2%2=1 by decide,pow_zero,pow_one,mul_one]
  simp only [map_add,map_mul]
  ring
private theorem biField1 (x:ℕ→E):(biActualInput (finiteBiLabels x)).b=finiteJetMonomial 9 (biScalarFields x (1:Fin 10)):=by
  rw [bi_actual_field_b]
  change (algebraMap ℚ (SecondBiE E) (1/1)*(((finiteBiLabels x) 1)*((finiteBiLabels x) 43))) + (algebraMap ℚ (SecondBiE E) (3/8)*(((finiteBiLabels x) 11)*((finiteBiLabels x) 43)))=finiteJetMonomial 9 ((algebraMap ℚ E (1/1)*((x 1))) + (algebraMap ℚ E (3/8)*((x 11))))
  rw [finiteJetMonomial_bi]
  rw [biLabelScalarAt x 1 (by decide) (by decide),
    biLabelScalarAt x 11 (by decide) (by decide),
    biLabelFirstAt x,
    biRatMap (1/1),
    biRatMap (3/8)]
  rw [show 9%2=1 by decide,show 9/2%2=0 by decide,pow_one,pow_zero,mul_one]
  simp only [map_add,map_mul]
  ring
private theorem biField2 (x:ℕ→E):(biActualInput (finiteBiLabels x)).d=finiteJetMonomial 8 (biScalarFields x (2:Fin 10)):=by
  rw [bi_actual_field_d]
  change (algebraMap ℚ (SecondBiE E) (1/1)*(((finiteBiLabels x) 24)))=finiteJetMonomial 8 ((algebraMap ℚ E (1/1)*((x 24))))
  rw [finiteJetMonomial_bi]
  simp [finiteBiLabels]
private theorem biField3 (x:ℕ→E):(biActualInput (finiteBiLabels x)).f=finiteJetMonomial 6 (biScalarFields x (3:Fin 10)):=by
  rw [bi_actual_field_f]
  change (algebraMap ℚ (SecondBiE E) (1/1)*(((finiteBiLabels x) 2)*((finiteBiLabels x) 44)))=finiteJetMonomial 6 ((algebraMap ℚ E (1/1)*((x 2))))
  rw [finiteJetMonomial_bi]
  simp [finiteBiLabels]
private theorem biField4 (x:ℕ→E):(biActualInput (finiteBiLabels x)).g=finiteJetMonomial 5 (biScalarFields x (4:Fin 10)):=by
  rw [bi_actual_field_g]
  change (algebraMap ℚ (SecondBiE E) (1/1)*(((finiteBiLabels x) 3)*((finiteBiLabels x) 43)))=finiteJetMonomial 5 ((algebraMap ℚ E (1/1)*((x 3))))
  rw [finiteJetMonomial_bi]
  simp [finiteBiLabels]
private theorem biField5 (x:ℕ→E):(biActualInput (finiteBiLabels x)).t=finiteJetMonomial 0 (biScalarFields x (5:Fin 10)):=by
  rw [bi_actual_field_t]
  change (algebraMap ℚ (SecondBiE E) (1/1)*(((finiteBiLabels x) 5)))=finiteJetMonomial 0 ((algebraMap ℚ E (1/1)*((x 5))))
  rw [finiteJetMonomial_bi]
  simp [finiteBiLabels]
private theorem biField6 (x:ℕ→E):(biActualInput (finiteBiLabels x)).c=finiteJetMonomial 0 (biScalarFields x (6:Fin 10)):=by
  rw [bi_actual_field_c]
  change (algebraMap ℚ (SecondBiE E) (1/1)*(((finiteBiLabels x) 7)))=finiteJetMonomial 0 ((algebraMap ℚ E (1/1)*((x 7))))
  rw [finiteJetMonomial_bi]
  simp [finiteBiLabels]
private theorem biField7 (x:ℕ→E):(biActualInput (finiteBiLabels x)).s=finiteJetMonomial 2 (biScalarFields x (7:Fin 10)):=by
  rw [bi_actual_field_s]
  change (algebraMap ℚ (SecondBiE E) (1/1)*(((finiteBiLabels x) 8)*((finiteBiLabels x) 44)))=finiteJetMonomial 2 ((algebraMap ℚ E (1/1)*((x 8))))
  rw [finiteJetMonomial_bi]
  simp [finiteBiLabels]
private theorem biField8 (x:ℕ→E):(biActualInput (finiteBiLabels x)).r=finiteJetMonomial 1 (biScalarFields x (8:Fin 10)):=by
  rw [bi_actual_field_r]
  change (algebraMap ℚ (SecondBiE E) (1/1)*(((finiteBiLabels x) 9)*((finiteBiLabels x) 43)))=finiteJetMonomial 1 ((algebraMap ℚ E (1/1)*((x 9))))
  rw [finiteJetMonomial_bi]
  simp [finiteBiLabels]
private theorem biField9 (x:ℕ→E):biActualE (finiteBiLabels x)=finiteJetMonomial 3 (biScalarFields x (9:Fin 10)):=by
  rw [bi_actual_field_e]
  change (algebraMap ℚ (SecondBiE E) (1/3)*(((finiteBiLabels x) 20)*((finiteBiLabels x) 43)*((finiteBiLabels x) 44)))=finiteJetMonomial 3 ((algebraMap ℚ E (1/3)*((x 20))))
  rw [finiteJetMonomial_bi]
  rw [biLabelScalarAt x 20 (by decide) (by decide),
    biLabelFirstAt x,
    biLabelSecondAt x,
    biRatMap (1/3)]
  simp only [map_mul]
  ring
theorem biNormalizedInput (x:ℕ→E):biActualInput (finiteBiLabels x)=finiteLowRowJet (biScalarFields x):=by
  apply rowInput_ext
  · exact biField0 x
  · exact biField1 x
  · exact biField2 x
  · exact biField3 x
  · exact biField4 x
  · rfl
  · exact biField5 x
  · rfl
  · exact biField6 x
  · exact biField7 x
  · exact biField8 x
theorem biNormalizedE (x:ℕ→E):biActualE (finiteBiLabels x)=finiteJetMonomial 3 (biScalarFields x 9):=biField9 x
#print axioms biNormalizedTarget
#print axioms biNormalizedInput
#print axioms biNormalizedE
#print axioms biChartAssignment_labels
#print axioms biChartAssignment_fields
end
end MultiplicationBudget.BReflection.Semilinear

import SecondPoleLinkJetResidue
import SecondFiniteChartPacked046
import SecondFiniteChartPacked047

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB MultiplicationBudget.StagesB
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
set_option exponentiation.threshold 2048

open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
local instance (T : Type) [CommRing T] [Algebra ℚ T] : Algebra ℚ (DualNumber T) :=
  secondDualRatAlgebra T


variable {E : Type} [CommRing E] [Nontrivial E] [Algebra ℚ E]
local notation "D" => DualNumber (DualNumber E)


def jet_x : RP := [(64^4,1)]
def jet_t : RP := [(64^5,1)]
def jet_d : RP := [(64^6,1)]

def jet_high_tail (r : RP) :=
  let a := jetDrop 6 (jetDrop 4 r)
  mergeRat (mulRat jet_x a) (mergeRat (negRat a) (jetDrop 4 r))

def jet_high_rp : Fin 7→RP :=
  let m := mergeRat (jet_high_tail chartPacked044Value682)
    (mergeRat (mulRat jet_d biProjectedRow1)
      (negRat (mulRat jet_t (mulRat jet_x biProjectedRow2))))
  ![[],[],[],mulRat jet_x biProjectedRow1,jet_high_tail chartPacked044Value680,
    jet_high_tail chartPacked044Value681,m]

def jet_low_rp (r : RP) :=
  mergeRat (pickLayer 0 0 0 r)
    (mergeRat (pickLayer 1 1 0 r) (mulRat (pickLayer 1 1 1 r) (mulRat jet_x biProjectedRow2)))

def jet_tangent_rp : Fin 7→RP :=
  ![chartPacked046Value751,chartPacked047Value752,chartPacked047Value753,
    chartPacked047Value754,chartPacked047Value755,chartPacked047Value756,chartPacked047Value757]

omit [Nontrivial E] in
theorem jet_vars (z : ℕ→E) :
    evalR 41 z jet_x=z 4 ∧ evalR 41 z jet_t=z 5 ∧ evalR 41 z jet_d=z 6 := by
  refine ⟨?_,?_,?_⟩
  · change algebraMap ℚ E 1*((z 0)^0*((z 1)^0*((z 2)^0*((z 3)^0*((z 4)^1*(evalMKey z 36 5 0))))))+0=z 4
    simp only [map_one,pow_zero,pow_one,evalMKey_zero,mul_one,one_mul,add_zero]
  · change algebraMap ℚ E 1*((z 0)^0*((z 1)^0*((z 2)^0*((z 3)^0*((z 4)^0*((z 5)^1*(evalMKey z 35 6 0)))))))+0=z 5
    simp only [map_one,pow_zero,pow_one,evalMKey_zero,mul_one,one_mul,add_zero]
  · change algebraMap ℚ E 1*((z 0)^0*((z 1)^0*((z 2)^0*((z 3)^0*((z 4)^0*((z 5)^0*((z 6)^1*(evalMKey z 34 7 0))))))))+0=z 6
    simp only [map_one,pow_zero,pow_one,evalMKey_zero,mul_one,one_mul,add_zero]

omit [Nontrivial E] in
theorem jet_tail_eval (z : ℕ→E) (r : RP)
    (h : expsLeR 41 20 (jetDrop 6 (jetDrop 4 r))=true) :
    evalR 41 z (jet_high_tail r)=jetTail z r := by
  unfold jet_high_tail jetTail
  rw [evalR_merge,evalR_merge,evalR_neg,evalR_mul _ _ (d1:=1) (d2:=20) (by decide) _
    _ (by decide +kernel) h,(jet_vars z).1]
  ring

omit [Nontrivial E] in
theorem jet_upper_eval (z : ℕ→E) (i : Fin 7) :
    evalR 41 z (jet_high_rp i)=jetHighValue z i := by
  obtain ⟨hx,ht,hd⟩ := jet_vars z
  fin_cases i
  · rfl
  · rfl
  · rfl
  · change evalR 41 z (mulRat jet_x biProjectedRow1)=z 4*evalR 41 z biProjectedRow1
    rw [evalR_mul _ _ (d1:=1) (d2:=20) (by decide) _ _ (by decide +kernel) (by decide +kernel),hx]
  · exact jet_tail_eval z chartPacked044Value680 (by decide +kernel)
  · exact jet_tail_eval z chartPacked044Value681 (by decide +kernel)
  change evalR 41 z (mergeRat (jet_high_tail chartPacked044Value682)
    (mergeRat (mulRat jet_d biProjectedRow1)
    (negRat (mulRat jet_t (mulRat jet_x biProjectedRow2)))))=
    jetTail z chartPacked044Value682+z 6*evalR 41 z biProjectedRow1-z 4*evalR 41 z biProjectedRow2*z 5
  rw [evalR_merge,evalR_merge,evalR_neg,jet_tail_eval _ _ (by decide +kernel),
    evalR_mul _ _ (d1:=1) (d2:=20) (by decide) _ _ (by decide +kernel) (by decide +kernel),
    evalR_mul _ _ (d1:=1) (d2:=20) (by decide) _ _ (by decide +kernel) (by decide +kernel),
    evalR_mul _ _ (d1:=1) (d2:=20) (by decide) _ _ (by decide +kernel) (by decide +kernel),hx,ht,hd]
  ring

omit [Nontrivial E] in
theorem jet_lower_eval (z : ℕ→E) (r : RP)
    (h : expsLeR 41 20 (pickLayer 1 1 1 r)=true) :
    evalR 41 z (jet_low_rp r)=jetLowValue z 1 r := by
  unfold jet_low_rp jetLowValue
  rw [evalR_merge,evalR_merge,evalR_mul _ _ (d1:=20) (d2:=20) (by decide) _ _ h (by decide +kernel),
    evalR_mul _ _ (d1:=1) (d2:=20) (by decide) _ _ (by decide +kernel) (by decide +kernel),
    (jet_vars z).1]
  ring

theorem jet_tangent_check (i : Fin 7) :
    expsLeR 41 20 (pickLayer 1 1 1 (jetLowRP i))=true ∧
    mergeRat (jet_low_rp (jetLowRP i)) (jet_high_rp i)=jet_tangent_rp i := by
  fin_cases i <;> decide +kernel

omit [Nontrivial E] in
theorem jet_tangent_eval (z : ℕ→E) (i : Fin 7) :
    evalR 41 z (jet_tangent_rp i)=jetValues z 1 i := by
  obtain ⟨h,e⟩ := jet_tangent_check i
  rw [←e,evalR_merge,jet_lower_eval _ _ h,jet_upper_eval]
  rfl

#print axioms jet_x
#print axioms jet_t
#print axioms jet_d
#print axioms jet_high_tail
#print axioms jet_high_rp
#print axioms jet_low_rp
#print axioms jet_tangent_rp
#print axioms jet_vars
#print axioms jet_tail_eval
#print axioms jet_upper_eval
#print axioms jet_lower_eval
#print axioms jet_tangent_check
#print axioms jet_tangent_eval
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

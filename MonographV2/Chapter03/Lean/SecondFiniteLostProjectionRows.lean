import SecondFiniteLostProjection
import SixthRatJetSound

namespace MultiplicationBudget.BReflection.Semilinear
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
noncomputable section
variable {E:Type} [Field E] [Algebra ℚ E]
set_option maxHeartbeats 1000000

def secondChartKeep (A B:Bool):ℕ→ℕ→ℕ→Bool
  | 0,_,_=>true
  | n+1,i,m=>(!secondChartCut A B i || m%64==0) && secondChartKeep A B n (i+1) (m/64)

def secondChartProject (A B:Bool) (n:ℕ) (p:RP):RP :=
  p.filter (fun r=>secondChartKeep A B n 0 r.1)

omit [Algebra ℚ E] in theorem secondChartKeep_eval (A B:Bool) (z:ℕ→E):∀ n i m,
  evalMKey (secondChartMask A B z) n i m =
    if secondChartKeep A B n i m then evalMKey z n i m else 0
  | 0,i,m=>by simp [secondChartKeep,evalMKey]
  | n+1,i,m=>by
    rw [evalMKey,secondChartKeep,secondChartKeep_eval A B z n (i+1) (m/64)]
    cases hc:secondChartCut A B i <;> cases hk:secondChartKeep A B n (i+1) (m/64)
    all_goals
      by_cases h:m%64=0 <;> simp [secondChartMask,hc,hk,h,evalMKey,zero_pow] at *

theorem secondChartProject_eval (A B:Bool) (z:ℕ→E) (n:ℕ):∀ p:RP,
    evalR n z (secondChartProject A B n p)=evalR n (secondChartMask A B z) p
  | []=>rfl
  | (m,c)::p=>by
    unfold secondChartProject
    rw [List.filter_cons]
    cases hk:secondChartKeep A B n 0 m <;>
      simp only [hk,Bool.false_eq_true,ite_false,ite_true,evalR,secondChartKeep_eval,
        mul_zero,zero_add]
    all_goals
      first | exact secondChartProject_eval A B z n p | rw [←secondChartProject_eval A B z n p];rfl

#print axioms secondChartKeep_eval
#print axioms secondChartProject_eval
end
end MultiplicationBudget.BReflection.Semilinear

import SecondPoleLinkPeakDirectionRead
import SecondPoleLinkPeakDirectionStage6
import SecondPoleLinkPeakDirectionStage8
import SecondPoleLinkPeakDirectionStage9
import SecondPoleLinkPeakDirectionStage10
import SixthRatJetNaturality

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 9600000
set_option maxRecDepth 62000
set_option exponentiation.threshold 2048


open MultiplicationBudget.BReflection.TransferBase64
variable {R : Type} [CommRing R] [Algebra ℚ R] (x : ℕ→R)

omit [Algebra ℚ R] in
theorem moveDigit : ∀ n i m,
    evalMKey x n (i+1) m=evalMKey (fun k=>x (k+1)) n i m
  | 0,_,_ => rfl
  | n+1,i,m => by rw [evalMKey,evalMKey,moveDigit n (i+1)]

theorem valueStamped (p : RP) (n : ℕ) (hn : n<64) :
    value x (stamped n p)=x 0^n*evalR 42 (fun i=>x (i+1)) p := by
  induction p with
  | nil => exact (mul_zero _).symm
  | cons t p ih =>
    obtain ⟨m,c⟩ := t
    change algebraMap ℚ R c*evalMKey x 43 0 (64*m+n)+value x (stamped n p)=_
    rw [ih,evalR,evalMKey,Nat.add_mod,Nat.mul_mod_right,
      Nat.mod_eq_of_lt hn,zero_add,Nat.mod_eq_of_lt hn,Nat.add_comm (64*m),
      Nat.add_mul_div_left _ _ (by decide : 0<64),Nat.div_eq_of_lt hn,zero_add,
      moveDigit x 42 0]
    ring

theorem stage (i : Fin 11) :
    Expr.agrees 1 (adjusted i) (Expr.lit (stamped (order i) (equations i)))=true := by
  fin_cases i
  · exact stage0
  · exact stage1
  · exact stage2
  · exact stage3
  · exact stage4
  · exact stage5
  · exact stage6
  · exact stage7
  · exact stage8
  · exact stage9
  · exact stage10

variable [Nontrivial R]

theorem unstamp (h : x 0^(1+1)=0) (hz : rows (NormalB.target (target x)) (data x)=0)
    (i : Fin 11) :
    x 0^order i*evalR 42 (fun j=>x (j+1)) (equations i)=0 := by
  have b : order i<64 := by unfold order;split <;> decide
  rw [←valueStamped x _ _ b]
  exact (Expr.eq_of_agrees x h (stage i)).symm.trans (readAdjusted x h hz i)

#print axioms moveDigit
#print axioms valueStamped
#print axioms stage
#print axioms unstamp
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional

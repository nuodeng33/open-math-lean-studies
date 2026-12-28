module

public import PairBReal.Definitions

/-! PAIR-CHARTS. Product identity giving (6) and (7) with the cross term of (3). -/
@[expose] public section
namespace MultiplicationBudget.PairBReal
open Filter Topology Set ABCCommon Polynomial PairB PairPrefix
noncomputable section

set_option maxHeartbeats 600000 in
lemma mixed_identity (p : Base) (u : Four) (b c f : ℝ) :
    operand p u * operand p ![1,b,c,f] - basisRows p (mix p u b c f) =
      C (u 1*b)*H p + C (u 2*c)*X^4 + C (u 3*f)*X^2 + C (u 0*b+u 1)*T p := by
  simp [operand,mix,basisRows,T,Ω]
  linear_combination (C (u 1)*C b) * L_sq p

lemma mixed_mem (p : Base) (u : Four) (b c f : ℝ) :
    operand p u * right p b c f - basisRows p (mix p u b (c+b*p 2) (f+b*p 3)) ∈ V p := by
  rw [right_eq,mixed_identity]
  exact (V p).add_mem ((V p).add_mem ((V p).add_mem (cMul _ (U_le_V p (H_mem p)))
    (cMul _ (E_le_V p x4E))) (cMul _ (E_le_V p x2E))) (cMul _ (T_mem p))

lemma basis_add (p : Base) (b : ℝ) (u v : Six) :
    basisRows p (b • u + v) = C b*basisRows p u + basisRows p v := by
  simp only [basisRows,Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_mul,map_add]
  ring

lemma recorded (p : Base) (u : Four) (b c f : ℝ) :
    left p u * right p b c f - completed (record p u b c f) ∈ V p := by
  have hh := (V p).add_mem (cMul b (cross_mem p)) (mixed_mem p u b c f)
  change left p u * right p b c f -
    (T p*H p + remainderRows p c f (-p 4*b) (-p 7*b)
      (b • Z p + mix p u b (c+b*p 2) (f+b*p 3))) ∈ V p
  rw [left,remainderRows,basis_add,right]
  rw [right] at hh
  simp only [map_neg,map_mul]
  convert hh using 1
  ring

end
end MultiplicationBudget.PairBReal

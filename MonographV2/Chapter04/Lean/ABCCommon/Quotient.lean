module

public import ABCCommon.Data
public import ABCCommon.Solve

/-! Explicit polynomial identities in the common six-row quotient of PAIR-CHARTS §§1–2. -/
@[expose] public section
namespace MultiplicationBudget.ABCCommon
open Polynomial
noncomputable section

variable (p : Base)

theorem L_mem : L p ∈ E := quartE _ _
theorem Lp_mem : Lp p ∈ E :=
  E.add_mem (E.add_mem (L_mem p) (cMul _ x2E)) (cMul _ xE)
theorem H_mem : H p ∈ U p := newRow E _
theorem T_mem : T p ∈ V p := newRow _ _
theorem E_le_U : E ≤ U p := le_sup_left
theorem U_le_V : U p ≤ V p := le_sup_left
theorem E_le_V : E ≤ V p := (E_le_U p).trans (U_le_V p)

theorem operand_mem (x : Fin 4 → ℝ) : operand p x ∈ U p :=
  (U p).add_mem ((U p).add_mem ((U p).add_mem (cMul _ (H_mem p))
    (E_le_U p (cMul _ (L_mem p)))) (E_le_U p (cMul _ x2E))) (E_le_U p (cMul _ xE))

lemma L_sq : L p^2 = H p - (C (p 2)*(L p*X^2)+C (p 3)*(L p*X)+C (p 4)*X^3) := by
  unfold H Lp
  ring

lemma square_identity (x : Fin 4 → ℝ) :
    operand p x ^ 2 - basisRows p (q p x) =
      C (x 1^2)*H p + C (x 2^2)*X^4 + C (x 3^2)*X^2 + C (2*x 0*x 1)*T p := by
  simp [operand,basisRows,q,T,Ω,map_ofNat]
  linear_combination (C (x 1))^2 * L_sq p

theorem square_mem (x : Fin 4 → ℝ) :
    operand p x ^ 2 - basisRows p (q p x) ∈ V p := by
  rw [square_identity]
  exact (V p).add_mem ((V p).add_mem ((V p).add_mem (cMul _ (U_le_V p (H_mem p)))
    (cMul _ (E_le_V p x4E))) (cMul _ (E_le_V p x2E))) (cMul _ (T_mem p))

lemma fourth_cross : L p * Lp p = H p - C (p 4)*X^3 := by
  rw [H,add_sub_cancel_right]

set_option maxHeartbeats 600000 in
lemma cross_identity :
    T p*Lp p - (-C (p 4)*(H p*X^3) - C (p 7)*X^7 + basisRows p (Z p)) =
      C (p 4*p 6-(p 1+p 3)*p 7)*X^4 - C (p 1*ρ p)*X^2 := by
  simp [T,Ω,basisRows,Z,ρ]
  have hj : Lp p = X^4+C (p 0+p 2)*X^2+C (p 1+p 3)*X := by
    simp only [Lp,L,quart,map_add]
    ring
  have hk : L p = X^4+C (p 0)*X^2+C (p 1)*X := rfl
  rw [map_add,map_add] at hj
  linear_combination (H p-C (p 5)*X^2-C (p 6)*X)*fourth_cross p -
    C (p 7)*X^3*hj - (C (p 4)*C (p 5)-(C (p 0)+C (p 2))*C (p 7))*X*hk

theorem cross_mem :
    T p*Lp p - (-C (p 4)*(H p*X^3) - C (p 7)*X^7 + basisRows p (Z p)) ∈ V p := by
  rw [cross_identity]
  exact E_le_V p (E.sub_mem (cMul _ x4E) (cMul _ x2E))

end
end MultiplicationBudget.ABCCommon

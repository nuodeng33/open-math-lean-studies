import QuadraticFloor
import SlotResponse

open Polynomial MultiplicationBudget.BudgetAsymptotics.Circuit
open MultiplicationBudget.ReverseBounds MultiplicationBudget.CutRanks
open MultiplicationBudget.Variations
open Module Submodule

namespace MultiplicationBudget.SlotResponse
noncomputable section
variable {K : Type} [Field K] [CharZero K] {P : Route K}
  {p : K[X]} {l k b r a : ℕ}

/-- The slot responses arise from the given program and readout. -/
theorem slot_rank_of_route (h : P.Valid b (k+l)) (ha : a≤k)
    (hit : p∈P.V (k+l)) (hd : p.natDegree=r)
    (hi : AlgebraicIndependent ℚ (fun i : Fin (r+1) => p.coeff i.val)) :
    ∃ R v, Trace p (P.V k) l R v ∧
      (k+2)*(2*l) ≤ (k+2)*finrank K (slots R)+(totalCost (k+l)-r-P.charges a) ∧
      finrank K (highQuotient (P.V k) (slots R) r) ≤ totalCost (k+l)-r-P.charges a := by
  obtain ⟨R,v,t⟩ := trace_exists h hit
  exact ⟨R,v,t,input_slot_rank h ha hd hi t⟩

#print axioms slot_rank_of_route
end
end MultiplicationBudget.SlotResponse

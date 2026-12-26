module

public import PairC.Curve

/-! PAIR-CHARTS. Fix the last three coordinates and lift a proportional pair by a reciprocal square parameter. -/
@[expose] public section
namespace MultiplicationBudget.PairC
open Filter Topology Set ABCCommon
noncomputable section

theorem Parallel.realize {p : Base} {K : Six} (h : Parallel p K) :
    (p,K) ∈ closure squareGraph := by
  obtain ⟨hs,_,hz,l,h₁,h₂⟩ := h
  let A (t : ℝ) := p 2+t^2*(K 3-2*l*p 5)
  let B (t : ℝ) := p 3+t^2*(K 4-2*l*p 6)
  let H (t : ℝ) := A t*B t/2+t^2*(2*l*p 7-K 5)
  let P (t : ℝ) : Base := ![p 0,p 1,p 2,p 3,H t,p 5,p 6,p 7]
  let Y (t : ℝ) : Six := ![(l*t)^2,l*A t,l*B t,K 3,K 4,K 5]
  refine sq_curve P Y ?_ ?_ ?_ ?_ ?_
  · apply continuous_pi
    intro i
    fin_cases i <;> simp [P,H,A,B] <;> fun_prop
  · apply continuous_pi
    intro i
    fin_cases i <;> simp [Y,A,B] <;> fun_prop
  · ext i
    fin_cases i <;> simp [P,H,A,B,hs]
  · ext i
    fin_cases i <;> simp [Y,A,B,hz,h₁,h₂]
  intro t ht
  refine ⟨![l*t,t⁻¹,A t/(2*t),B t/(2*t)],?_⟩
  ext i
  fin_cases i <;> simp [q,P,Y,H,A,B] <;> field_simp <;> ring

end
end MultiplicationBudget.PairC

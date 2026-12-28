module
public import Ch6Upper.Plane56AffineMotion
public import Ch6Upper.Plane56Exact

@[expose] public section

/-! The regular assertion of Section 6.7, with both inverse branches discharged. -/
namespace Ch6Upper.Plane56
open Filter Topology Polynomial MultiplicationBudget JetWords.LowPlane
noncomputable section

theorem regular_three_coordinates {p : ℝ[X]} (hp : Centered p) (hr : 0 < lowSize p)
    (hy : ∀ j : ℕ, 6 ≤ j → j ≤ 54 → |p.coeff j| ≤ (1/2^100) * (lowSize p/64)^(56-j)) :
    Word.Trace (inputs ℝ) Word.gates p ∧
    ∃ f : TargetSpace → ProgramParams, DifferentiableAt ℝ f (coordinates p) ∧
      Function.Surjective (fderiv ℝ finalImage (f (coordinates p))) ∧
      ∀ᶠ y in 𝓝 (coordinates p), finalImage (f y) = y ∧
        Word.Trace (inputs ℝ) Word.gates (rowsPoly y) := by
  obtain ⟨_,_,pos⟩ := Pos.inverse_exists
  obtain ⟨_,_,neg⟩ := Neg.inverse_exists
  exact regular_from_branches hp hr hy pos neg

#print axioms regular_three_coordinates
end
end Ch6Upper.Plane56

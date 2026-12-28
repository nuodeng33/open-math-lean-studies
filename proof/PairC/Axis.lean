module

public import PairC.Curve

/-! PAIR-CHARTS. The two exceptional axes are realized by sending one lower coefficient to infinity. -/
@[expose] public section
namespace MultiplicationBudget.PairC
open Filter Topology Set ABCCommon
noncomputable section

lemma left_curve (p : Base) (K : Six) (h₀ : K 0 = 0)
    (h₁ : K 2 = 0) (h₂ : K 4 = 0) : (p,K) ∈ closure squareGraph := by
  let a (t : ℝ) := t*K 1/2
  let B (t : ℝ) := t*K 3/2
  let z (t : ℝ) := t*K 5/2
  let Y (t : ℝ) : Six :=
    ![a t^2, K 1,2*a t*z t,
      K 3-p 2*(B t)^2+2*a t*B t*p 5,
      2*B t*z t-p 3*(B t)^2+2*a t*B t*p 6,
      K 5-p 4*(B t)^2+2*a t*B t*p 7]
  refine sq_curve (fun _ => p) Y continuous_const ?_ rfl ?_ ?_
  · apply continuous_pi
    intro i
    fin_cases i <;> simp [Y,a,B,z] <;> fun_prop
  · ext i
    fin_cases i <;> simp [Y,a,B,z,h₀,h₁,h₂]
  intro t ht
  refine ⟨![a t,B t,t⁻¹,z t],?_⟩
  ext i
  fin_cases i <;> simp [Y,q,a,B,z] <;> field_simp

lemma right_curve (p : Base) (K : Six) (h₀ : K 0 = 0)
    (h₁ : K 1 = 0) (h₂ : K 3 = 0) : (p,K) ∈ closure squareGraph := by
  let a (t : ℝ) := t*K 2/2
  let B (t : ℝ) := t*K 4/2
  let z (t : ℝ) := t*K 5/2
  let Y (t : ℝ) : Six :=
    ![a t^2, 2*a t*z t,K 2,
      2*B t*z t-p 2*(B t)^2+2*a t*B t*p 5,
      K 4-p 3*(B t)^2+2*a t*B t*p 6,
      K 5-p 4*(B t)^2+2*a t*B t*p 7]
  refine sq_curve (fun _ => p) Y continuous_const ?_ rfl ?_ ?_
  · apply continuous_pi
    intro i
    fin_cases i <;> simp [Y,a,B,z] <;> fun_prop
  · ext i
    fin_cases i <;> simp [Y,a,B,z,h₀,h₁,h₂]
  intro t ht
  refine ⟨![a t,B t,z t,t⁻¹],?_⟩
  ext i
  fin_cases i <;> simp [Y,q,a,B,z] <;> field_simp

theorem Axis.realize {K : Six} (h : Axis K) (p : Base) : (p,K) ∈ closure squareGraph := by
  rcases h with ⟨e,⟨u,v⟩|⟨u,v⟩⟩
  · exact left_curve p K e u v
  exact right_curve p K e u v

end
end MultiplicationBudget.PairC

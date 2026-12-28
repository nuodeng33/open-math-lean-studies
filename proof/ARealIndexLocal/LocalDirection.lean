module

public import ARealIndexLocal.LinearShape
public import ARealIndexFrame.SphereSeam
public import ARealIndexLocal.DirectionPhase

@[expose] public section

namespace MultiplicationBudget.ARealIndexLocal
open unitInterval Set Filter Topology
open MultiplicationBudget.AEndWinding
open MultiplicationBudget.ARealIndex.Sphere
noncomputable section

local instance : Fact (0 < (2*Real.pi : ℝ)) := ⟨by positivity⟩

def circleVector (t : I) : ℝ × ℝ :=
  (Real.cos (2*Real.pi*(t:ℝ)),Real.sin (2*Real.pi*(t:ℝ)))

theorem circleVector_cont : Continuous circleVector := by unfold circleVector; fun_prop

theorem circleVector_unit (t : I) : (circleVector t).1^2+(circleVector t).2^2=1 := by
  unfold circleVector
  linarith [Real.sin_sq_add_cos_sq (2*Real.pi*(t:ℝ))]

theorem circleVector_ne (t : I) : circleVector t≠0 := by
  intro H
  have h := circleVector_unit t
  rw [H] at h
  norm_num at h

theorem circleVector_closed : circleVector 1=circleVector 0 := by
  unfold circleVector
  simp

theorem circleVector_norm_le_one (t : I) : ‖circleVector t‖≤1 := by
  rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs]
  exact ⟨Real.abs_cos_le_one _,Real.abs_sin_le_one _⟩

-- Reconstructed last proof using restored LinearShape.deform_one.
theorem rotated_reflected_angle (a b c d : ℝ) (h : det2 a b c d ≠ 0) :
    ∃ φ : ℝ, ∀ t : I,
      deform a b c d 1 (circleVector t)=
        (Real.cos (φ+orient a b c d*(2*Real.pi*(t:ℝ))),
          Real.sin (φ+orient a b c d*(2*Real.pi*(t:ℝ)))) := by
  obtain ⟨φ,hc,hs⟩ := normalized_vector_angle a c (firstLen a c)
    (firstLen_pos a b c d h) (firstLen_sq a c)
  refine ⟨φ,?_⟩
  intro t
  rw [deform_one,←hc,←hs]
  unfold circleVector orient
  split
  · rw [one_mul,Real.cos_add,Real.sin_add]
    simp
  · rw [neg_one_mul,Real.cos_add,Real.sin_add,Real.cos_neg,Real.sin_neg]
    apply Prod.ext <;> dsimp <;> ring

end
end MultiplicationBudget.ARealIndexLocal

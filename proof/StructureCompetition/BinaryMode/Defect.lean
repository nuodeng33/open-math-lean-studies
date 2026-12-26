module

public import StructureCompetition.BinaryMode.Saturation

/-! Saturation of a contraction outside one basis vector determines its entire quadratic defect. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {c : ℝ} {A : E →L[ℝ] F}

private lemma affine_nonpositive {a b : ℝ} (h : ∀ t : ℝ, t*a ≤ b) : a=0 := by
  by_contra ne
  have hx := h ((b+1)/a)
  rw [div_mul_cancel₀ _ ne] at hx
  linarith

/-- The term linear in t in the defect on t*x+y must vanish when the
quadratic coefficient vanishes. -/
theorem saturated_inner (bound : ∀ z, ‖A z‖^2 ≤ c*‖z‖^2)
    {x : E} (eq : ‖A x‖^2 = c*‖x‖^2) (y : E) :
    ⟪A x,A y⟫ = c*⟪x,y⟫ := by
  have h : ∀ t : ℝ, t*(2*(⟪A x,A y⟫ - c*⟪x,y⟫)) ≤ c*‖y‖^2 - ‖A y‖^2 := by
    intro t
    have ht := bound (t • x + y)
    rw [map_add,map_smul,norm_add_sq_real,norm_add_sq_real,real_inner_smul_left,
      real_inner_smul_left,norm_smul,norm_smul,mul_pow,mul_pow,eq] at ht
    linarith only [ht]
  linarith only [affine_nonpositive h]

variable {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (i : ι)

lemma defect_linear (bound : ∀ z, ‖A z‖^2 ≤ c*‖z‖^2)
    (sat : ∀ j, j≠i → ‖A (b j)‖^2=c) (x y : E) :
    c*⟪x,y⟫ - ⟪A x,A y⟫ =
      ⟪b i,x⟫ * (c*⟪b i,y⟫ - ⟪A (b i),A y⟫) := by
  classical
  have exp : ∑ j, ⟪b j,x⟫ • b j = x := by
    simpa only [OrthonormalBasis.repr_apply_apply] using b.sum_repr x
  calc
    _ = c*⟪∑ j, ⟪b j,x⟫ • b j,y⟫ - ⟪A (∑ j, ⟪b j,x⟫ • b j),A y⟫ := by rw [exp]
    _ = ∑ j, ⟪b j,x⟫ * (c*⟪b j,y⟫ - ⟪A (b j),A y⟫) := by
      rw [sum_inner,map_sum,sum_inner,Finset.mul_sum,←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul,real_inner_smul_left,real_inner_smul_left]
      ring
    _ = _ := by
      apply Finset.sum_eq_single i
      · intro j _ h
        have eq : ‖A (b j)‖^2 = c*‖b j‖^2 := by rw [sat j h,b.orthonormal.1 j]; ring
        rw [saturated_inner bound eq y,sub_self,mul_zero]
      · exact fun h => (h (Finset.mem_univ _)).elim

theorem defect_formula (bound : ∀ z, ‖A z‖^2 ≤ c*‖z‖^2)
    (sat : ∀ j, j≠i → ‖A (b j)‖^2=c) (x : E) :
    c*‖x‖^2 - ‖A x‖^2 = ⟪b i,x⟫^2 * (c-‖A (b i)‖^2) := by
  have h := defect_linear b i bound sat x x
  have h' := defect_linear b i bound sat x (b i)
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
  rw [real_inner_comm (b i) x,real_inner_comm (A (b i)) (A x)] at h'
  rw [h,h',real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,b.orthonormal.1 i]
  ring

end
end StructureCompetition.BinaryMode

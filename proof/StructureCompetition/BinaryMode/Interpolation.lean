module

public import StructureCompetition.BinaryMode.SingularFrame

/-! Continuous interpolation to a scalar Gram matrix in a sufficiently large range. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {d : ℕ}

def frameMap (b : OrthonormalBasis (Fin d) ℝ E) (w : Fin d → F)
    (c : Fin d → ℝ) : E →L[ℝ] F :=
  ∑ i, c i • (innerSL ℝ (b i)).smulRight (w i)

theorem frameMap_apply (b : OrthonormalBasis (Fin d) ℝ E) (w : Fin d → F)
    (c : Fin d → ℝ) (x : E) :
    frameMap b w c x = ∑ i, (⟪b i,x⟫ * c i) • w i := by
  unfold frameMap
  change (ContinuousLinearMap.apply ℝ F x) (∑ i, c i • (innerSL ℝ (b i)).smulRight (w i)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change c i • ⟪b i,x⟫ • w i = _
  rw [smul_smul,mul_comm]

theorem frameMap_sq (b : OrthonormalBasis (Fin d) ℝ E) {w : Fin d → F}
    (hw : Orthonormal ℝ w) (c : Fin d → ℝ) (x : E) :
    ‖frameMap b w c x‖^2 = ∑ i, ⟪b i,x⟫^2 * (c i)^2 := by
  rw [←real_inner_self_eq_norm_sq,frameMap_apply,hw.inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [mul_pow,←sq]

theorem frameMap_reconstruct (T : E →L[ℝ] F) (b : OrthonormalBasis (Fin d) ℝ E)
    (w : Fin d → F) (ht : ∀ i, T (b i)=‖T (b i)‖ • w i) :
    frameMap b w (fun i => ‖T (b i)‖)=T := by
  apply ContinuousLinearMap.ext
  intro x
  have sum : ∑ i, ⟪b i,x⟫ • b i = x := by
    simpa only [OrthonormalBasis.repr_apply_apply] using b.sum_repr x
  rw [frameMap_apply]
  conv_rhs => rw [←sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  conv_rhs => rw [map_smul,ht]
  rw [mul_smul]

theorem gram_interpolation [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (T : E →L[ℝ] F) (h : finrank ℝ E ≤ finrank ℝ F) (r : ℝ) :
    ∃ A : ℝ → E →L[ℝ] F, Continuous A ∧ A 0=T ∧
      ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x,
        ‖A t x‖^2 = (1-t)*‖T x‖^2 + t*r^2*‖x‖^2 := by
  obtain ⟨b,w,hw,ht⟩ := singular_frame T rfl h
  let c := fun t i => Real.sqrt ((1-t)*‖T (b i)‖^2 + t*r^2)
  let A := fun t => frameMap b w (c t)
  have hz : A 0=T := by
    simpa [A,c] using frameMap_reconstruct T b w ht
  refine ⟨A,?_,hz,?_⟩
  · unfold A frameMap c
    fun_prop
  intro t mem x
  obtain ⟨h0,h1⟩ := mem
  have hc (i) : (c t i)^2 = (1-t)*‖T (b i)‖^2 + t*r^2 :=
    Real.sq_sqrt (add_nonneg (mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg _))
      (mul_nonneg h0 (sq_nonneg _)))
  have hf := frameMap_sq b hw (fun i => ‖T (b i)‖) x
  rw [frameMap_reconstruct T b w ht] at hf
  rw [hf,←b.sum_sq_inner_right x,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  unfold A
  rw [frameMap_sq b hw]
  apply Finset.sum_congr rfl
  intro i _
  rw [hc]
  ring

end
end StructureCompetition.BinaryMode

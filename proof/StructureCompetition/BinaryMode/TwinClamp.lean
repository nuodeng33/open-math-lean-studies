module

public import StructureCompetition.BinaryMode.TwinEigen

/-! Rounding each selected block to one preserves every product norm of the completed map. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

variable {m n k d : ℕ} {T : Tensor m n} {D : Tensor k n}

namespace SkewSet
variable {K : Vec n →L[ℝ] Vec n} (P : SkewSet K d)

theorem cancel_plane (x : Vec 2) (y : Vec n) :
    ∑ i, (1-P.value i)*⟪P.high i,x ⊗ₜ[ℝ] y⟫^2 =
      ∑ i, (1-P.value i)*⟪P.low i,x ⊗ₜ[ℝ] y⟫^2 := by
  apply sub_eq_zero.mp
  rw [←Finset.sum_sub_distrib]
  simp only [←mul_sub,high,low,twin_difference,fstLeg,sndLeg,TensorProduct.inner_tmul]
  rw [Fintype.sum_sum_type,←Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  simp only [value,left,right,Sum.elim_inl,Sum.elim_inr,inner_neg_left]
  ring

def boost (i) := Real.sqrt (2/(1+P.value i))

theorem boost_le (i) : 1≤P.boost i := by
  have hv := P.nonneg i
  apply (sq_le_sq₀ zero_le_one (Real.sqrt_nonneg _)).mp
  rw [one_pow,Real.sq_sqrt (by positivity),le_div_iff₀ (by positivity)]
  linarith only [P.le_one i]

theorem boost_cost (i) : ((P.boost i)^2-1)*(1+P.value i)=1-P.value i := by
  have hv := P.nonneg i
  rw [boost,Real.sq_sqrt (by positivity),sub_mul,div_mul_cancel₀ _ (by positivity)]
  ring

theorem boost_cancel (x : Vec 2) (y : Vec n) :
    ∑ i, ((P.boost i)^2-1)*(1+P.value i)*⟪P.high i,x ⊗ₜ[ℝ] y⟫^2 =
      ∑ i, (1-P.value i)*⟪P.low i,x ⊗ₜ[ℝ] y⟫^2 := by
  simp only [P.boost_cost,P.cancel_plane]

theorem clamp (S : SkewSet (crossBlock T D) d) (hw : Whole T D) (hd : 2*n≤2*d+m)
    (hn : 0<n) :
    ∃ U : Tensor m n, OrthogonalMultiplication U ∧
      energy (T-U) ≤ 2*(n:ℝ)-energy T+2*S.cost := by
  have h : finrank ℝ (Domain n) ≤ Fintype.card (Twins d)+finrank ℝ (Vec m) := by
    rwa [finrank_domain,twins_card,finrank_vec]
  obtain ⟨U,hu,he⟩ := retain T D S.frames.1 S.frames.2.1 S.frames.2.2
    (S.high_eigen hw) (S.low_eigen hw) S.boost_le h
  have ho : OrthogonalMultiplication U := by
    intro x y
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [hu,S.boost_cancel,joint_sq,hw,mul_pow,sub_add_cancel]
  rw [(orthogonal_iff hn (orthogonal_spectral hn ho)).mpr ho] at he
  exact ⟨U,ho,he.trans (by linarith only [S.low_sum hw])⟩

end SkewSet

end
end StructureCompetition.BinaryMode

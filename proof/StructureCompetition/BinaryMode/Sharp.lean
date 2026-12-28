module

public import StructureCompetition.BinaryMode.OddModel

/-! Sharp global values and witnesses in all stated real dimensions. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

variable {n m d : ℕ}

theorem oddTensor_spectral (h : n=2*d+1) : spectral (oddTensor h)=1 := by
  have hn : 0<n := by omega
  apply le_antisymm
  · apply (spectral_le_iff hn _ _).mpr
    intro x hx y hy
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [oddTensor_sq,hx,hy,one_pow,mul_one]
    exact sub_le_self _ (sq_nonneg _)
  let e := standard 2 0
  have he : ‖e‖=1 := (standard 2).orthonormal.1 0
  have h0 : e 1 = 0 := by simp [e,standard]
  have val : ‖oddTensor h (e ⊗ₜ[ℝ] axis h)‖=1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [oddTensor_sq,he,axis_unit,h0]
    norm_num
  exact val.symm.trans_le (test_le _ he (axis_unit h))

theorem oddTensor_energy (h : n=2*d+1) : energy (oddTensor h) = 2*(n:ℝ)-1 := by
  have f := energy_deficit (oddTensor h) (standard 2) (standard n)
  rw [oddTensor_spectral,Fintype.sum_prod_type,Fin.sum_univ_two] at f
  have h0 : standard 2 0 1 = 0 := by simp [standard]
  have h1 : standard 2 1 1 = 1 := by simp [standard]
  simp only [oddTensor_sq,OrthonormalBasis.norm_eq_one,h0,h1,one_pow,mul_one,one_mul,
    zero_mul,zero_pow (by decide : (2:ℕ)≠0),sub_zero,sub_self,sub_sub_cancel,
    Finset.sum_const_zero,zero_add,OrthonormalBasis.sum_sq_inner_left,axis_unit] at f
  linarith only [f]

theorem capacity_attained (hn : 0<n) (hm : n≤m) :
    ∃ T : Tensor m n, spectral T=1 ∧ energy T=capacity m n := by
  unfold capacity
  split
  next h =>
    obtain ⟨rfl,⟨d,hd⟩⟩ := h
    exact ⟨oddTensor hd,oddTensor_spectral hd,oddTensor_energy hd⟩
  next h =>
    obtain ⟨T,hT⟩ := ordinary_orthogonal hm h
    have hs := orthogonal_spectral hn hT
    exact ⟨T,hs,(orthogonal_iff hn hs).mpr hT⟩

theorem ratio_attained (hn : 0<n) (hm : n≤m) :
    ∃ T : Tensor m n, T≠0 ∧ (ratio T)^2 = 1/capacity m n := by
  obtain ⟨T,hs,he⟩ := capacity_attained hn hm
  have ht : T≠0 := (energy_zero_iff T).not.mp ((capacity_pos hn).trans_eq he.symm).ne'
  exact ⟨T,ht,by rw [ratio_sq,hs,he,one_pow]⟩

end
end StructureCompetition.BinaryMode

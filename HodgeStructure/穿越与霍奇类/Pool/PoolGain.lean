import PoolFunctional

open Matrix Module MeasureTheory Set Finset
namespace TestCost
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {S B : Matrix ι ι ℝ}

theorem exact_cost {d : ι → ℝ} (h : Bᵀ * B = diagonal d) (x : ι → ℝ) :
    (B *ᵥ x) ⬝ᵥ (B *ᵥ x) = sumCost d x := by
  have e : (B *ᵥ x) ⬝ᵥ (B *ᵥ x) = x ⬝ᵥ (Bᵀ * B) *ᵥ x := by
    rw [← mulVec_mulVec,dotProduct_mulVec x,vecMul_transpose]
  rw [e,h]
  unfold sumCost dotProduct
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mulVec_diagonal]
  ring

theorem value_pos {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i)
    (h : Bᵀ * B = diagonal d) (hn : B ≠ 0) : ∃ i, 0 < d i := by
  by_contra! hh
  have he : d = 0 := funext fun i => le_antisymm (hh i) (hd i)
  simp only [he,Pi.zero_def,diagonal_zero] at h
  apply hn
  apply Matrix.conjTranspose_mul_self_eq_zero.mp
  rwa [conjTranspose_eq_transpose_of_trivial]

theorem gain [Nontrivial ι] (hn : B ≠ 0) (hp : S.PosSemidef) (hd : 1 ≤ S.det) :
    ∃ m : ι → ℤ, m ≠ 0 ∧
      (B *ᵥ castVec m) ⬝ᵥ (B *ᵥ castVec m) < (B * S * Bᵀ).trace := by
  obtain ⟨A,ha⟩ := root_matrix hp
  obtain ⟨U,hu,d,hp',he⟩ := orthogonalize (B * A)
  have hb : A * U * (A * U)ᵀ = S := by
    rw [transpose_mul,←mul_assoc,mul_assoc A,hu,mul_one,ha]
  have hl : 1 ≤ |(A * U).det| := by
    have ht := congrArg Matrix.det hb
    rw [det_mul,det_transpose] at ht
    rw [← ht] at hd
    nlinarith [sq_abs (A * U).det,abs_nonneg (A * U).det]
  have hne : B * A * U ≠ 0 := by
    intro h
    have hz : IsUnit (A * U) := by
      rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
      exact abs_pos.mp (lt_of_lt_of_le zero_lt_one hl)
    apply hn
    apply hz.mul_left_inj.mp
    rwa [zero_mul,←mul_assoc]
  obtain ⟨m,x,hm,hx,hv⟩ := strict_point (A * U) hl hp' (value_pos hp' he hne)
  refine ⟨m,hm,?_⟩
  have hg : ((B*A*U) *ᵥ x) ⬝ᵥ ((B*A*U) *ᵥ x) < ((B*A*U) * (B*A*U)ᵀ).trace := by
    rw [exact_cost he,trace_mul_comm,he,trace_diagonal]
    exact hx
  rw [Matrix.mul_assoc B A,←mulVec_mulVec,hv,transpose_mul,←Matrix.mul_assoc,
    Matrix.mul_assoc B,hb] at hg
  exact hg

end
end TestCost

import KSFinalExact

namespace KSFinal
noncomputable section

variable {K A I : Type*} [Field K] [Ring A] [Algebra K A]


namespace Forms
variable {N : Type*} [Fintype N] [DecidableEq N]

theorem matrix_trace (T : Module.End K (Square K N)) :
    LinearMap.trace K _ T = ∑ i, ∑ j, T (Matrix.single i j 1) i j := by
  have hx (x : Square K N) : (∑ i, ∑ j, x i j • Matrix.single i j (1:K)) = x := by
    ext a b
    simp only [Matrix.sum_apply,Matrix.smul_apply,Matrix.single_apply,smul_eq_mul,
      mul_ite,mul_one,mul_zero,ite_and]
    simp
  have hT : T = ∑ i, ∑ j, (Matrix.entryLinearMap K K i j).smulRight
      (T (Matrix.single i j 1)) := by
    apply LinearMap.ext
    intro x
    conv_lhs => rw [← hx x]
    simp only [map_sum, map_smul,LinearMap.sum_apply,LinearMap.smulRight_apply]
    rfl
  conv_lhs => rw [hT]
  simp only [map_sum,LinearMap.trace_smulRight]
  rfl

variable (C : (Square K N)ˣ) (hc : C.val.transpose = -C.val)

theorem skew_trace :
    LinearMap.trace K _ (adjoint C hc).ρ = -(Fintype.card N:K) := by
  rw [matrix_trace]
  have h (i j : N) : (adjoint C hc).ρ (Matrix.single i j 1) i j =
      -((C⁻¹).val i j * C.val j i) := by
    rw [adjoint_val,Matrix.transpose_single,Matrix.mul_apply]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (by
      intro k _ hk
      rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hk,zero_mul])]
    rw [Matrix.mul_single_apply_same,mul_one,flip hc i j,mul_neg]
  simp only [h,Finset.sum_neg_distrib,← Matrix.mul_apply,Units.inv_mul,
    Matrix.one_apply_eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]

end Forms
end
end KSFinal

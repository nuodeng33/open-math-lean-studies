import ResidueFrameShort

namespace ResidueFrame

variable {k a : ℕ} {K R S : Type*} [Field K] [Ring R] [Ring S]
    [Algebra K R] [Algebra K S] {z : K} {B : R}

theorem trace_weight (c : Fin k → K) (B X : R) :
    Matrix.trace (twist c B * Matrix.diagonal (fun _ => X)) =
      (∑ i, c i) • (B*X) := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_diagonal,twist,block_diag,
    smul_mul_assoc,Finset.sum_smul]

theorem zero_reduction (c : Fin k → K) (f : R →ₐ[K] S) (hb : f B=0) :
    (twist c B).map f=twist c (0:S) := by
  ext i j
  rw [Matrix.map_apply,short_zero,twist,block_entry,map_add]
  simp [apply_ite (⇑f),hb]

theorem nil_smul (r : K) (hb : B^a=0) : (r • B)^a=0 := by
  rw [smul_pow,hb,smul_zero]

theorem recode (h : IsPrimitiveRoot z a) (hk : k<a) (hk₀ : k≠0)
    (f : R →ₐ[K] S) (hred : f B=0) (hb : B^a=0) :
    ∃ U : Square k R, U^a=0 ∧
      (∀ i j : Fin k, f (U i j) = if j.val+1=i.val then 1 else 0) ∧
      ∀ X : R, Matrix.trace (U * Matrix.diagonal (fun _ => X)) = B*X := by
  let c := labels k z
  let r := ∑ i, c i
  have hr : r≠0 := labels_nonzero h hk hk₀
  refine ⟨twist c (r⁻¹ • B), short_nil h hk.le (nil_smul _ hb),?_,?_⟩
  · have e : f (r⁻¹ • B)=0 := by rw [map_smul,hred,smul_zero]
    intro i j
    exact (congrArg (fun T : Square k S => T i j) (zero_reduction c f e)).trans (short_zero c i j)
  · intro X
    rw [trace_weight,smul_mul_assoc]
    exact smul_inv_smul₀ hr (B*X)

end ResidueFrame

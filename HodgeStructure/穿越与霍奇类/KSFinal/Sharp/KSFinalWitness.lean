import KSFinalTriple

namespace KSFinal
noncomputable section

variable {K A I : Type*} [Field K] [Ring A] [Algebra K A]

namespace Triple

variable [Fintype I] [DecidableEq I] (F : Family K I A)

/-- For odd word length the off-diagonal block is switched to the negative copy. -/
def lane (s : Finset I) : Fin 3 := if s.card % 2 = 0 then 1 else 2

omit [Fintype I] [DecidableEq I] in
theorem lane_ne (s : Finset I) : lane s ≠ 0 := by
  unfold lane
  split <;> decide

def test (s : Finset I) : Block A := Matrix.single 0 (lane s) (F.word s).val

theorem test_shift (s : Finset I) (i : I) :
    (amplify F).τ i (test F s) = if i ∈ s then -(test F s) else test F s := by
  apply ((amplify F).isUnit i).mul_right_cancel
  rw [(amplify F).shift,ite_mul,neg_mul]
  ext a b
  change (Matrix.diagonal (flipLast (F.E i)) * test F s) a b =
    (if i ∈ s then -(test F s * Matrix.diagonal (flipLast (F.E i))) else
      test F s * Matrix.diagonal (flipLast (F.E i))) a b
  rw [Matrix.diagonal_mul]
  by_cases hab : 0 = a ∧ lane s = b
  · obtain ⟨rfl,rfl⟩ := hab
    have hv := F.shift i (F.word s).val
    rw [F.word_sign] at hv
    by_cases hs : i ∈ s <;> by_cases he : s.card % 2 = 0 <;>
      simp [hs, Matrix.mul_diagonal, test, flipLast,lane, he,← hv,Family.label]
  · have ht : test F s a b = 0 := Matrix.single_apply_of_ne _ _ _ _ _ hab
    by_cases hs : i ∈ s <;> simp [hs,Matrix.mul_diagonal,ht]

omit [Fintype I] [DecidableEq I] in
theorem off_diag (s : Finset I) (i : I) :
    Matrix.trace ((amplify F).E i * test F s) = 0 := by
  change Matrix.trace (Matrix.diagonal (flipLast (F.E i)) * test F s) = 0
  apply Finset.sum_eq_zero
  intro a _
  change (Matrix.diagonal (flipLast (F.E i)) * test F s) a a = 0
  rw [Matrix.diagonal_mul, test,Matrix.single_apply_of_ne 0 (lane s) (F.word s).val a a (by
    intro h
    exact lane_ne s (h.2.trans h.1.symm)),mul_zero]

omit [DecidableEq I] [Fintype I] in
theorem test_visible [Nontrivial A] [Invertible (2:K)] (J : Adjoint K A) (s : Finset I) :
    (adj J).mask (test F s) ≠ 0 := by
  intro he
  have h := congrArg (fun X : Block A => X 0 (lane s)) he
  change ((adj J).mask (test F s)) 0 (lane s) = 0 at h
  rw [Adjoint.mask_val,Matrix.smul_apply,Matrix.add_apply,adj_entry,test,
    Matrix.single_apply_same,Matrix.single_apply_of_ne 0 (lane s) (F.word s).val (lane s) 0
      (by intro h; exact lane_ne s h.1.symm),map_zero,add_zero] at h
  exact (smul_ne_zero (show ⅟(2:K) ≠ 0 by rw [invOf_eq_inv];exact inv_ne_zero (Invertible.ne_zero _)) (F.word s).isUnit.ne_zero) h

variable [Invertible (2:K)] (J : Adjoint K A) (hJ : ∀ i, J.ρ (F.E i) = F.E i)
    (L : A →ₗ[K] K) (hL : ∀ x y, L (x*y)=L (y*x)) (htr : ∀ x, L (J.ρ x) = L x)
include hJ

theorem masked_sign (s : Finset I) (i : I) :
    (amplify F).τ i ((adj J).mask (test F s)) =
    if i ∈ s then -((adj J).mask (test F s)) else (adj J).mask (test F s) := by
  rw [Adjoint.mask_val,map_smul,map_add,
      ← (amplify F).τ_adjoint (adj J) (adj_fixed F J hJ),test_shift]
  split
  · rw [map_neg,← neg_add,smul_neg]
  · rfl

omit [DecidableEq I] in
include hL htr in
theorem masked_zero (s : Finset I) :
    (amplify F).proj (trace L) ((adj J).mask (test F s)) = 0 := by
  have he := (amplify F).proj_mask (adj J) (adj_fixed F J hJ) (trace L) (trace_cyclic L hL)
    (adj_trace J L htr)
  change ((amplify F).proj (trace L) * (adj J).mask) (test F s) = 0
  rw [he,Family.proj_val]
  apply Finset.sum_eq_zero
  intro i _
  have ht : trace L ((amplify F).E i * test F s) = 0 := by
    change L (Matrix.trace ((amplify F).E i * test F s)) = _
    rw [off_diag,map_zero]
  rw [ht,mul_zero,zero_smul]

end Triple
end
end KSFinal

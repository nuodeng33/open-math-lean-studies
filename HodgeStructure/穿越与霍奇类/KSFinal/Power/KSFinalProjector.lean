import KSFinalSpectrum
import KSFinalExtract

namespace KSFinal
noncomputable section

variable {K A I : Type*} [Field K] [Ring A] [Algebra K A]

namespace Family
variable [DecidableEq I] [Fintype I]

variable (F : Family K I A)
variable (L : A →ₗ[K] K) (hL : ∀ x y, L (x*y) = L (y*x))
include hL


omit [Fintype I] [DecidableEq I] in
theorem trace_move (i : I) (x y : A) : L (x * F.τ i y) = L (F.τ i x * y) := by
  rw [← F.trace_invariant L hL i (x * _), F.τ_mul, F.τ_involution]

omit [Fintype I] [DecidableEq I] in
theorem trace_axes (i j : I) (hij : i ≠ j) [Invertible (2:K)] :
    L (F.E i * F.E j) = 0 := by
  have ht := hL (F.E j) (F.E i)
  rw [F.anti j i hij.symm,map_neg] at ht
  have hh : (2:K) • L (F.E i * F.E j) = 0 := by
    rw [two_smul]
    exact (congrArg (· + L (F.E i * F.E j)) ht.symm).trans (neg_add_cancel _)
  exact (smul_eq_zero.mp hh).resolve_left (Invertible.ne_zero _)

def proj : Module.End K A where
  toFun x := ∑ i, ((F.ν i * L 1)⁻¹ * L (F.E i * x)) • F.E i
  map_add' x y := by simp only [mul_add,map_add,add_smul,Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [mul_smul_comm,map_smul,smul_smul,RingHom.id_apply,Finset.smul_sum]
    rfl

omit hL [DecidableEq I] in
theorem proj_val (x : A) :
    F.proj L x = ∑ i, ((F.ν i * L 1)⁻¹ * L (F.E i * x)) • F.E i := rfl

theorem proj_commute (j : I) (x : A) :
    F.τ j (F.proj L x) = F.proj L (F.τ j x) := by
  rw [F.proj_val,F.proj_val,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,F.trace_move L hL,F.τ_letter]
  split
  · rfl
  · rw [neg_mul,map_neg,mul_neg,neg_smul,smul_neg]

variable [Invertible (2:K)]

omit [DecidableEq I] in
theorem proj_letter (h1 : L 1 ≠ 0) (j : I) : F.proj L (F.E j) = F.E j := by
  rw [F.proj_val,Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (by
    intro i _ hi
    rw [F.trace_axes L hL i j hi,mul_zero,zero_smul])]
  rw [F.sq,map_smul,smul_eq_mul,inv_mul_cancel₀ (mul_ne_zero (F.nz j) h1),one_smul]

omit [DecidableEq I] in
theorem proj_idem (h1 : L 1 ≠ 0) (x : A) : F.proj L (F.proj L x) = F.proj L x := by
  rw [F.proj_val L x, map_sum]
  simp only [map_smul,F.proj_letter L hL h1]

omit hL [Invertible (2:K)] in
theorem sum_axes (j : I) : (∑ i : I, F.τ i (F.E j)) =
    ((2:K) - (Fintype.card I:K)) • F.E j := by
  have he (i : I) : F.τ i (F.E j) = (if i = j then (2:K) • F.E j else 0) - F.E j := by
    rw [F.τ_letter,two_smul]
    split <;> abel
  simp only [he,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte,
    Finset.sum_const,Finset.card_univ,sub_smul,Nat.cast_smul_eq_nsmul]

omit hL [Invertible (2:K)] in
theorem sum_on_proj (x : A) : (∑ i : I, F.τ i (F.proj L x)) =
    ((2:K) - (Fintype.card I:K)) • F.proj L x := by
  simp only [F.proj_val,map_sum,map_smul]
  rw [Finset.sum_comm,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.smul_sum,F.sum_axes,smul_comm]

/-- Recover the trace-orthogonal projector from an observation whose residual
    term is the sum of the letter conjugations. The test is dimension-uniform. -/
theorem recover_projector [CharZero K] (m : ℕ) (hm : 4 < m) (h1 : L 1 = m)
    (R : Subalgebra K (Module.End K A)) (T : Module.End K A) (ht : T ∈ R)
    (hT : ∀ x, T x = (m:K) • F.proj L x - (2:K) • (∑ i : I, F.τ i x)) :
    F.proj L ∈ R := by
  have hne : L 1 ≠ 0 := by rw [h1]; exact Nat.cast_ne_zero.mpr (by omega)
  exact recover_by_filter R T _ _ _ (signal_separated m _ hm) ht
    (signal_formula F.τ F.τ_involution F.τ_commute T _ m (F.proj_idem L hL hne)
      (F.proj_commute L hL) hT (F.sum_on_proj L))

end Family
end
end KSFinal

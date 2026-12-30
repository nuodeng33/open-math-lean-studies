import KSFinalEvenTrace

open CliffordAlgebra
namespace KSFinal
noncomputable section

variable {K M N : Type*} [Field K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {Q : QuadraticForm K M} {Q' : QuadraticForm K N}

variable {n : ℕ}

namespace Frame
variable (B : Frame Q n)


variable [Invertible (2:K)]

theorem dual_exists (s : Finset (Fin n)) :
    ∃ y : even Q, y.val * (B.basic s).val = 1 ∧ (B.basic s).val * y.val = 1 := by
  obtain ⟨y,hy,hy'⟩ := isUnit_iff_exists.mp (B.basic_unit s)
  have hrev : involute y = y := by
    apply (B.basic_unit s).mul_left_cancel
    have hh := congrArg involute hy
    rw [map_mul, involute_eq_of_mem_even (B.basic s).property,map_one] at hh
    exact hh.trans hy.symm
  exact ⟨⟨y,involute_fixed_even hrev⟩,hy',hy⟩

theorem trace_pair_zero (s t : Finset (Fin n)) (h : s ≠ t) (y : even Q)
    (hy' : (B.basic s).val * y.val = 1) :
    regularTrace Q (y.val * (B.basic t).val) = 0 := by
  have hdiff : ¬∀ i, i ∈ s ↔ i ∈ t := fun e => h (Finset.ext e)
  obtain ⟨i,hi⟩ := not_forall.mp hdiff
  apply B.tests.trace_odd (regularTrace Q) regularTrace_cyclic i
  apply (B.basic_unit s).mul_left_cancel
  have hh := B.tests.τ_mul i (B.basic s).val (y.val * (B.basic t).val)
  rw [← mul_assoc,hy',one_mul,B.tests_basic,B.tests_basic] at hh
  rw [mul_neg,← mul_assoc,hy',one_mul]
  by_cases hs : i ∈ s
  · have ht : i ∉ t := fun ht => hi ⟨fun _ => ht,fun _ => hs⟩
    rw [ite_eq_left hs,ite_eq_right ht,neg_mul] at hh
    exact neg_eq_iff_eq_neg.mp hh.symm
  · have ht : i ∈ t := Classical.byContradiction fun ht =>
      hi ⟨fun h => (hs h).elim,fun h => (ht h).elim⟩
    rw [ite_eq_right hs,ite_eq_left ht] at hh
    exact hh.symm

include B in
theorem trace_nondegenerate [CharZero K] (x : even Q)
    (h : ∀ y : even Q, regularTrace Q (y.val * x.val) = 0) : x = 0 := by
  obtain ⟨f,rfl⟩ := B.combine_bijective.2 x
  have he : (B.combine f).val = ∑ s, f s • (B.basic s).val := by
    change (even Q).val.toLinearMap (∑ s, f s • B.basic s) = _
    rw [map_sum]
    simp only [map_smul]
    rfl
  have hz : f = 0 := by
    funext s
    obtain ⟨y,hy,hy'⟩ := B.dual_exists s
    have hh := h y
    rw [he,Finset.mul_sum,map_sum,Finset.sum_eq_single_of_mem s (Finset.mem_univ _) (by
      intro t _ ht
      rw [mul_smul_comm,map_smul,B.trace_pair_zero s t ht.symm y hy',smul_zero])] at hh
    rw [mul_smul_comm,map_smul,hy] at hh
    exact (smul_eq_zero.mp hh).resolve_right (regularTrace_one B)
  rw [hz,map_zero]

end Frame
end
end KSFinal

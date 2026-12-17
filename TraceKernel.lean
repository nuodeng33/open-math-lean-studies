module

public import TraceTriangular

@[expose] public section

/-! The common kernel in §2 is exactly the constant row-scale direction. -/
open Matrix
open scoped BigOperators

namespace IE28
noncomputable section

private theorem trace_evalExpansion {n : ℕ} (c w d : Fin n → ℝ) (L : Matrix (Fin n) (Fin n) ℝ)
    (hw : vandermonde c *ᵥ d = w) :
    trace (diagonal w * L) =
      ∑ k : Fin n, d k * trace (diagonal (fun i => c i ^ (k : ℕ)) * L) := by
  have h (i : Fin n) : w i = ∑ k : Fin n, c i ^ k.val * d k :=
    (congrFun hw i).symm
  simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul, h, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun i _ => by ring))

theorem trace_common_kernel {n : ℕ} (c : Fin (n+1) → ℝ)
    (hc : Function.Injective c) (w : Fin (n+1) → ℝ) :
    (∀ j : Fin (n+1), 0 < j.val → trace (diagonal w * ordinaryL c ^ j.val) = 0) ↔
      ∃ a : ℝ, ∀ i, w i = a := by
  constructor
  · intro H
    let V := vandermonde c
    have hd : IsUnit V.det := isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hc)
    let d := V⁻¹ *ᵥ w
    have hw : V *ᵥ d = w := by
      dsimp [d]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv V hd, Matrix.one_mulVec]
    have hz (k : Fin (n+1)) (hk : 0 < k.val) : d k = 0 := by
      by_contra hne
      let t := Finset.univ.filter (fun k : Fin (n+1) => 0 < k.val ∧ d k ≠ 0)
      have ht : t.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, hne⟩⟩
      let j := t.max' ht
      have hj : j ∈ t := Finset.max'_mem t ht
      have jj := (Finset.mem_filter.mp hj).2
      have H0 := H j jj.1
      rw [trace_evalExpansion c w d _ hw,
        Finset.sum_eq_single_of_mem j (Finset.mem_univ j)] at H0
      · exact jj.2 ((mul_eq_zero.mp H0).resolve_right
          (ne_of_gt (trace_ordinaryL_monomial_pos c hc j.isLt)))
      · intro q _ hq
        rcases lt_or_gt_of_ne hq with hqj | hjq
        · rw [trace_ordinaryL_monomial_lt c hc hqj j.isLt, mul_zero]
        · have hqpos : 0 < q.val := lt_trans jj.1 hjq
          have hqd : d q = 0 := by
            by_contra hnq
            exact (not_le_of_gt hjq) (t.le_max' q (Finset.mem_filter.mpr
              ⟨Finset.mem_univ q, hqpos, hnq⟩))
          rw [hqd, zero_mul]
    refine ⟨d 0, fun i => ?_⟩
    have h := (congrFun hw i).symm
    change w i = ∑ k : Fin (n+1), c i ^ k.val * d k at h
    rw [h, Finset.sum_eq_single_of_mem 0 (Finset.mem_univ 0)]
    · simp
    · intro q _ hq
      exact mul_eq_zero.mpr (Or.inr (hz q (Nat.pos_of_ne_zero (fun h => hq (Fin.ext h)))))
  · rintro ⟨a, hw⟩ j hj
    have hw' : w = fun i => a * c i ^ 0 := by funext i; simp [hw]
    have H : diagonal w = a • diagonal (fun i => c i ^ 0) := by
      rw [← Matrix.diagonal_smul]
      congr 1
    rw [H, Matrix.smul_mul, Matrix.trace_smul, trace_ordinaryL_monomial_lt c hc hj j.isLt,
      smul_zero]

#print axioms IE28.trace_common_kernel

end
end IE28

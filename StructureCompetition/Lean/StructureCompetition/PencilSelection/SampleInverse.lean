module

public import StructureCompetition.PencilSelection.TenSamples

/-!
# A polynomial identity from the ten samples

ONE-DIRECTION-SHARED.md §3. Exact inversion of the evaluation matrix
expresses X as a polynomial combination of the two relations. Hence
there is no other common finite root.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {p q : ℝ[X]} {x : ℝ}

theorem sample_identity (hp : p.natDegree ≤ 7) (hq : q.natDegree ≤ 5)
    (hp₀ : p.eval 0 = 0) (hq₀ : q.eval 0 = 0) (h : (sampleMatrix p q).det ≠ 0) :
    ∃ c : Fin 10 → ℝ, ∑ j, sampleTerm p q j*C (c j) = X := by
  have hs := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))
  obtain ⟨c,hc⟩ := hs (fun i => sampleAt i.val)
  refine ⟨c,sub_eq_zero.mp (testNodes_unique ?_ ?_ ?_)⟩
  · apply (natDegree_sub_le ..).trans
    exact max_le (natDegree_sum_le_of_forall_le _ _ (fun j _ =>
      (natDegree_mul_C_le ..).trans (sample_degree hp hq j))) (by simp)
  · rw [eval_sub,eval_finsetSum,eval_X,sub_zero]
    exact Finset.sum_eq_zero (fun i _ => by rw [eval_mul,sample_zero hp₀ hq₀,zero_mul])
  intro i
  rw [eval_sub,eval_finsetSum,eval_X,sub_eq_zero]
  simp only [eval_mul,eval_C]
  exact congrFun hc i

theorem sample_unique (hp : p.natDegree ≤ 7) (hq : q.natDegree ≤ 5)
    (hp₀ : p.eval 0 = 0) (hq₀ : q.eval 0 = 0) (h : (sampleMatrix p q).det ≠ 0)
    (hx : p.eval x = 0) (hy : q.eval x = 0) : x = 0 := by
  obtain ⟨c,hc⟩ := sample_identity hp hq hp₀ hq₀ h
  have he := congrArg (eval x) hc
  rw [eval_finsetSum,eval_X,Finset.sum_eq_zero (fun i _ => by
    rw [eval_mul,sample_zero hx hy,zero_mul])] at he
  exact he.symm

theorem ten_invertible {A B : TenMatrix}
    (h : ∀ i j, |(B*A) i j - (if i=j then (1:ℝ) else 0)| < 1/20) : A.det ≠ 0 := by
  have hd : (B*A).det ≠ 0 := by
    apply det_ne_zero_of_sum_row_lt_diag
    intro i
    have he : ∑ j ∈ Finset.univ.erase i, ‖(B*A) i j‖ ≤ 9*(1/20:ℝ) := by
      apply le_trans (Finset.sum_le_card_nsmul _ _ (1/20:ℝ) ?_)
      · rw [Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin,
          nsmul_eq_mul]
        norm_num
      intro j hj
      have ht := h i j
      rw [ite_eq_right (Ne.symm (Finset.mem_erase.mp hj).1),sub_zero] at ht
      exact (Real.norm_eq_abs _).trans_le ht.le
    have ht := h i i
    rw [ite_eq_left rfl] at ht
    rw [Real.norm_eq_abs]
    linarith only [he,(abs_lt.mp ht).1,le_abs_self ((B*A) i i)]
  rw [Matrix.det_mul] at hd
  exact right_ne_zero_of_mul hd

end
end StructureCompetition.PencilSelection

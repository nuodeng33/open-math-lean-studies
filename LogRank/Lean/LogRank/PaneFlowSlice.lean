module

public import LogRank.PaneFlowSpectrum

/-! Dyadic spectral pieces and the final remainder of the list. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PaneFlow

open Finset Real Matrix Jet Moment
open scoped Classical

variable {H L Z Y : Type} [Fintype H] [Fintype L] [Fintype Z]


namespace Band
variable [DecidableEq H] {v : Y → H → ℝ} {T : Finset Y}
    (A : Spectrum v T) (S : Finset H)

def part (x : H → ℝ) : H → ℝ := incl A S *ᵥ ((incl A S)ᵀ *ᵥ x)

def below (j : ℕ) : Finset H := univ.filter fun i => A.val i ≤ 1 / (2:ℝ)^j

def slice (j : ℕ) : Finset H := below A j \ below A (j+1)

def weight (j : ℕ) := (↑(slice A j).card : ℝ) * (1/(2:ℝ)^(j+1))

theorem weight_nn (j : ℕ) : 0 ≤ weight A j := by unfold weight; positivity

theorem slice_bounds {j : ℕ} {i : H} (hi : i ∈ slice A j) :
    1 / (2:ℝ)^(j+1) ≤ A.val i ∧ A.val i ≤ 2 * (1 / (2:ℝ)^(j+1)) := by
  simp only [slice,mem_sdiff,below,mem_filter,mem_univ,true_and,not_le] at hi
  refine ⟨hi.2.le,hi.1.trans_eq ?_⟩
  rw [pow_succ]
  field_simp

theorem below_next (j : ℕ) : below A (j+1) ⊆ below A j := by
  intro i hi
  simp only [below,mem_filter,mem_univ,true_and] at hi ⊢
  exact hi.trans (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by omega)))

theorem part_norm (x : H → ℝ) :
    part A S x ⬝ᵥ part A S x = test (incl A S)ᵀ x := by
  change test (incl A S) _ = _
  rw [test_cov,gram,one_mulVec]
  rfl

theorem part_short (x : H → ℝ) : part A S x ⬝ᵥ part A S x ≤ x ⬝ᵥ x := by
  rw [part_norm]
  exact (short A S).trans x

theorem part_sum (x : H → ℝ) (i : H) :
    part A S x i = ∑ j ∈ S, A.frame i j * (A.frame.col j ⬝ᵥ x) := by
  change (∑ j : ↥S, incl A S i j * ((incl A S)ᵀ *ᵥ x) j) = _
  exact sum_attach S (fun j => A.frame i j * (A.frame.col j ⬝ᵥ x))

theorem part_all (x : H → ℝ) : part A univ x = x := by
  have hh : A.frame *ᵥ (A.frameᵀ *ᵥ x) = x := by rw [mulVec_mulVec,A.right,one_mulVec]
  apply Eq.trans _ hh
  funext i
  rw [part_sum]
  rfl

theorem sum_le (ht : T.Nonempty) (hv : ∀ i ∈ T, v i ⬝ᵥ v i ≤ 1) :
    ∑ i, A.val i ≤ 1 := by
  have hh := covariance_trace v T
  rw [A.diag,trace_mul_comm,← Matrix.mul_assoc,A.left,Matrix.one_mul,trace_diagonal] at hh
  exact hh.trans_le (avg_le ht hv)

theorem parts (ht : T.Nonempty) (hv : ∀ i ∈ T, v i ⬝ᵥ v i ≤ 1)
    (n : ℕ) (x : H → ℝ) :
    ∑ j ∈ range n, part A (slice A j) x = x - part A (below A n) x := by
  have h₀ : below A 0 = univ := by
    ext i
    simp only [below,mem_filter,mem_univ,true_and,pow_zero,div_one,iff_true]
    exact (single_le_sum (f := A.val) (fun j _ => A.nonneg j) (mem_univ i)).trans
      (sum_le A ht hv)
  have hs (j : ℕ) : part A (slice A j) x =
      part A (below A j) x - part A (below A (j+1)) x := by
    funext i
    simp only [Pi.sub_apply,part_sum,slice,sum_sdiff_eq_sub (below_next A j)]
  simp only [hs]
  rw [sum_range_sub' (fun j => part A (below A j) x),h₀,part_all]

theorem weight_le (ht : T.Nonempty) (hv : ∀ i ∈ T, v i ⬝ᵥ v i ≤ 1) (j : ℕ) :
    weight A j ≤ 1 := by
  have hh : weight A j ≤ ∑ i ∈ slice A j, A.val i := by
    unfold weight
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun _ hi => (slice_bounds A hi).1
  exact hh.trans ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun i _ _ => A.nonneg i)).trans (sum_le A ht hv))

theorem slice_avg (j : ℕ) :
    avg T (fun i => test (incl A (slice A j))ᵀ (v i)) ≤ 2 * weight A j := by
  rw [read_avg]
  apply (sum_le_sum fun _ hi => (slice_bounds A hi).2).trans
  rw [sum_const,nsmul_eq_mul,weight]
  exact le_of_eq (by ring)

theorem below_avg (n : ℕ) :
    avg T (fun i => test (incl A (below A n))ᵀ (v i)) ≤
    (Fintype.card H : ℝ) * (1/(2:ℝ)^n) := by
  rw [read_avg]
  apply (sum_le_sum fun i hi => (mem_filter.mp hi).2).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (by positivity)

end Band

end LogRank.PaneFlow

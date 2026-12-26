module

public import TR03.Budget
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Extending an observation set, with error controlled by an arbitrary
low-rank positive part of the remaining covariance. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03
open Matrix Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ} {l u : ι → ℝ} {A B : Sq ι}

theorem priced_tail (hl : Positive l) (hu : ∀ i, 0 ≤ u i) (hu' : ∀ i, u i ≤ 1)
    (hc : 2 * ∑ i, u i ≤ (k:ℝ)) :
    (k+1 : ℝ) * elem univ (k+1) l ≤ 2 * (∑ i, (1-u i)*l i) * elem univ k l := by
  let F (J I : Finset ι) := 2 * (∑ i ∈ I \ J, (1-u i)) * ∏ i ∈ I, l i
  calc
    _ ≤ ∑ I ∈ powersetCard (k+1) univ, ∑ i ∈ I, F (I.erase i) I := by
      rw [elem,mul_sum]
      refine sum_le_sum fun I hi => ?_
      have he (i : ι) (hi : i ∈ I) : I \ I.erase i = {i} := by
        ext j
        by_cases h : j = i <;> simp [h,hi]
      have hf : ∑ i ∈ I, F (I.erase i) I = 2 * (∑ i ∈ I, (1-u i)) * ∏ i ∈ I, l i := by
        rw [mul_sum,sum_mul]
        exact sum_congr rfl fun i hi => by unfold F; rw [he i hi,sum_singleton]
      rw [hf]
      refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun i _ => (hl i).le)
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,(mem_powersetCard.mp hi).2,
        Nat.cast_add,Nat.cast_one]
      have hh := sum_le_sum_of_subset_of_nonneg (f := u) (subset_univ I) (fun i _ _ => hu i)
      linarith only [hh,hc]
    _ ≤ _ := by
      rw [sum_flags,elem,mul_sum]
      refine sum_le_sum fun J _ => ?_
      rw [mul_sum,sum_mul]
      calc
        _ = ∑ i ∈ Jᶜ, 2 * ((1-u i)*l i) * ∏ j ∈ J, l j := by
          refine sum_congr rfl fun i hi => ?_
          have hn := mem_compl.mp hi
          have he : insert i J \ J = {i} := by ext j; by_cases h : j = i <;> simp [h,hn]
          unfold F
          rw [he,sum_singleton,prod_insert hn]
          ring
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun i _ _ => mul_nonneg (mul_nonneg (by norm_num)
            (mul_nonneg (sub_nonneg.mpr (hu' i)) (hl i).le)) (prod_nonneg fun j _ => (hl j).le))

theorem observation_extension (hA : A.PosDef) (hB : B.IsHermitian)
    (hd : (A-B).PosSemidef) (hr : 2*B.rank ≤ k) (hk : k < Fintype.card ι) :
    ∃ I : Pick ι k, err A I.val ≤ 2*(A-B).trace := by
  obtain ⟨V,hV⟩ := real_diag hA.isHermitian
  let l := hA.isHermitian.eigenvalues
  have hl : Positive l := hA.eigenvalues_pos
  have hv : gram l V = A := hV
  have hd' : (gram l V-B).PosSemidef := by rwa [hv]
  obtain ⟨u,hu,hu',he,hp⟩ := spectral_prices V hB hd'
  have ht : 2 * ∑ i, u i ≤ (k : ℝ) := by rw [he]; exact_mod_cast hr
  have hy : y k l ≤ 2*(A-B).trace := by
    rw [y,← mul_div_assoc,div_le_iff₀ (elem_top_pos hl hk.le)]
    rw [hv] at hp
    exact (priced_tail hl hu hu' ht).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by norm_num)) (elem_top_pos hl hk.le).le)
  obtain ⟨I,hI⟩ := (x_le_iff hl hk.le _).mp ((x_le_y hl hk).trans hy) V
  rw [hv] at hI
  exact ⟨I,hI⟩

theorem extend_on_projection (hA : A.PosDef) {Q : Sq ι} (hQ : Projection Q)
    (hr : 2*Q.trace ≤ k) (hk : k < Fintype.card ι) :
    ∃ I : Pick ι k, err A I.val ≤ 2*((1-Q)*A).trace := by
  obtain ⟨V,hV⟩ := real_diag hA.isHermitian
  let l := hA.isHermitian.eigenvalues
  have hl : Positive l := hA.eigenvalues_pos
  have hv : gram l V = A := hV
  obtain ⟨u,hu,hu',he,hp⟩ := projection_prices V hQ l
  have ht : 2 * ∑ i, u i ≤ (k : ℝ) := by rwa [he]
  have hy : y k l ≤ 2*((1-Q)*A).trace := by
    rw [y,← mul_div_assoc,div_le_iff₀ (elem_top_pos hl hk.le)]
    rw [hv] at hp
    rw [← hp]
    exact priced_tail hl hu hu' ht
  obtain ⟨I,hI⟩ := (x_le_iff hl hk.le _).mp ((x_le_y hl hk).trans hy) V
  rw [hv] at hI
  exact ⟨I,hI⟩

variable {κ : Type*} [Fintype κ]

theorem annihilator (M : Matrix κ ι ℝ) :
    ∃ Q : Sq ι, Projection Q ∧ M * (1-Q) = 0 ∧ Q.trace ≤ Fintype.card κ := by
  have hu : (Mᵀ * M).IsHermitian := by
    rw [isHermitian_iff_isSymm]
    change (Mᵀ * M)ᵀ = Mᵀ * M
    rw [transpose_mul,transpose_transpose]
  obtain ⟨Q,hQ,he,ht⟩ := support_projector hu
  refine ⟨Q,hQ,?_,?_⟩
  · apply Matrix.conjTranspose_mul_self_eq_zero.mp
    rw [conjTranspose_eq_transpose_of_trivial,transpose_mul,transpose_sub,
      hQ.symm,transpose_one,← Matrix.mul_assoc,Matrix.mul_assoc _ Mᵀ M,Matrix.sub_mul,
      Matrix.one_mul,he,sub_self,Matrix.zero_mul]
  rw [ht]
  exact Nat.cast_le.mpr ((rank_mul_le_left _ _).trans (rank_le_card_width _))

end TR03

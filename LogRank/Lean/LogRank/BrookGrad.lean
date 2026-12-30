module

public import LogRank.BrookGradProduct

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {I J : Type} [Fintype I] {d k m n : ℕ} {F G : FieldOf I}

open GradProof

theorem GradProof.collect_grad {B : Pairing I} (hb : ∀ U, 0 ≤ B U U)
    (k : ℕ) (F : FieldOf I) :
    ∑ i, collect B k (part i F) (part i F) ≤ ((k:ℝ)+1) * collect B (k+1) F F := by
  unfold collect
  rw [sum_comm,sum_range_succ' (fun t => (t.factorial:ℝ)⁻¹ * layers B t F F) (k+1)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (mul_nonneg (by positivity) (layers_nonneg hb 0 F))) (by positivity : 0 ≤ (k:ℝ)+1))
  rw [mul_sum]
  refine sum_le_sum fun t ht => ?_
  have ht' : t ≤ k := Nat.lt_succ_iff.mp (mem_range.mp ht)
  rw [← mul_sum,← layers_succ]
  have hn : (t.factorial:ℝ)⁻¹ =
      ((t:ℝ)+1) * ((t+1).factorial:ℝ)⁻¹ := by
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    have hf : (t.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero t
    field_simp
  rw [hn,mul_assoc]
  exact mul_le_mul_of_nonneg_right (add_le_add_left (Nat.cast_le.mpr ht') _)
    (mul_nonneg (by positivity) (layers_nonneg hb (t+1) F))

theorem grad_mul_le (hf : Within k F) (hg : Within m G) (hk : k+m ≤ d) :
    ∑ i, sqMean d (part i F * G) ≤ (k:ℝ) * sqMean d (F*G) := by
  cases k with
  | zero =>
    have h0 (i : I) := part_of_zero i hf
    simp only [h0,zero_mul,Nat.cast_zero,sqMean,Pi.zero_apply,map_zero,mul_zero,sum_const_zero,le_refl]
  | succ k =>
    rw [← expand_square hf hg hk,Nat.cast_add,Nat.cast_one]
    refine le_trans ?_ (collect_grad (merged_nonneg d G) k F)
    exact le_of_eq (sum_congr rfl fun i _ => (expand_square (hf.part i) hg (by omega)).symm)

theorem grad_le (hf : Within k F) (hk : k ≤ d) :
    ∑ i, sqMean d (part i F) ≤ (k:ℝ) * sqMean d F := by
  simpa only [mul_one] using grad_mul_le hf (Within.one 0) (show k+0 ≤ d by omega)

end LogRank.Square.Fast.Brook

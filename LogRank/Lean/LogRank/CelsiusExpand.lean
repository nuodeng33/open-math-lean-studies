module

public import LogRank.CelsiusWord

/-! The finite derivative expansion of a squared product, with either cutoff enlarged freely. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Celsius

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook

variable {I J : Type} [Fintype I] [Fintype J] {d k m n : ℕ}
    {F G : FieldOf I} {a b g : I → ℝ} {ρ : ℝ}

open Brook.GradProof

theorem layer_words (B : Pairing I) (F : FieldOf I) (n : ℕ) :
    layers B n F F = ∑ w : Tape I n, B (wordPart w F) (wordPart w F) := by
  induction n generalizing F with
  | zero => rw [Fintype.sum_unique]; rfl
  | succ n ih =>
    rw [layers_succ,Match.sum_cons]
    exact sum_congr rfl fun i _ => by simp only [wordPart_cons,ih]

theorem collect_index (B : Pairing I) (F : FieldOf I) (m : ℕ) :
    collect B m F F = ∑ p : Index I m, fee p * B (sample p F) (sample p F) := by
  unfold collect
  simp only [layer_words]
  exact (index_sum (fun _ w => B (wordPart w F) (wordPart w F)) m).symm

theorem product_expand (hf : Within k F) (hg : Within m G) (hk : k+m ≤ d)
    (hn : d ≤ n) :
    sqMean d (F*G) =
      ∑ p : Index I n, fee p * ∑ q : Index I n, fee q *
        (bracket d (sample p F) (sample q G))^2 := by
  rw [← expand_square hf hg hk,← collect_stable (lin_merged _ _ _) hf _ (show k ≤ n by omega),
    collect_index]
  refine sum_congr rfl fun p _ => congrArg (fee p * ·) ?_
  rw [merged,collect_stable (lin_kernel _ _ _) hg _ (show m ≤ d by omega),
    ← collect_stable (lin_kernel _ _ _) hg _ (show m ≤ n by omega),collect_index]
  exact sum_congr rfl fun q _ => by rw [GradProof.kernel,sq]

theorem single_expand (hf : Within k F) (hk : k ≤ d) (hn : d ≤ n) :
    sqMean d F = ∑ p : Index I n, fee p * (bracket d (sample p F) 1)^2 := by
  have h := expand_square hf (Within.one 0) (show k+0 ≤ d by omega)
  rw [mul_one,← collect_stable (lin_merged _ _ _) hf _ (hk.trans hn),collect_index] at h
  rw [← h]
  refine sum_congr rfl fun p _ => ?_
  rw [merged,collect_stable (lin_kernel _ _ _) (Within.one 0) _ (Nat.zero_le _)]
  simp only [collect,zero_add,range_one,sum_singleton,Nat.factorial_zero,Nat.cast_one,
    inv_one,layers,GradProof.kernel,one_mul,sq]

end LogRank.Celsius

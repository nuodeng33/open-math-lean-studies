module

public import LogRank.BrookSourcePair

/-! The bottom input and the terminal output are paid at their actual weights. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real Matrix Jet Compression
open scoped Classical
variable {I J H : Type} [Fintype I] [Fintype J] [Fintype H] {d k m n : ℕ}

variable {Z : Type} [Fintype Z] {u : Coef Z d} {t : ℝ} {N : ℕ}

theorem rate_pairs (hu : central u) (ht : t ≤ bandTime (N+1)) :
    PairCost (SourceProof.weighted (changeProduct (Q u))
      (fun i => W (bandTime (N+1)) (band u N i) t / √(b (band u N i) t))
      (fun i => √(b (band u N i) t))) (2^19) := by
  let a := band u N
  let T := bandTime (N+1)
  let f (i : Key Z d) := W T (a i) t / √(b (a i) t)
  refine SourceProof.weighted_pairs (changeProduct_cost (Q_right u))
    (e := fun i => if a i ≤ N then f i else 0)
    (r := fun i => if a i ≤ N then 0 else f i)
    (p := fun i => if a i = 0 then 1 else 0) (u := √(b 0 t))
    (g := fun i => if a i = 0 then 0 else √(b (a i) t))
    ?_ ?_ ?_ ?_ ?_ ?_ ((changeProduct_bound hu).rates N t)
  · intro i
    change f i = _
    split <;> simp
  · intro i
    change √(b (a i) t) = _
    split
    · rename_i hi
      rw [hi, zero_add, mul_one]
    rw [mul_zero, add_zero]
  · intro i
    split
    · have h₁ := W_pos T (a i) t
      have h₂ := b_pos (a i) t
      unfold f
      refine pow_le_one₀ (by positivity) ?_
      rw [← mul_div_assoc, div_le_one (by positivity)]
      exact (mul_le_of_le_one_right (sqrt_nonneg _) (W_le_one _ ht)).trans
        (sqrt_le_sqrt (b_mono t (Nat.zero_le _)))
    norm_num
  · intro i
    split
    · norm_num
    rename_i hi
    have hb : 1 ≤ b (a i) t := (b_last ht).trans (b_mono t (by omega))
    have hw := W_pos T (a i) t
    unfold f
    refine pow_le_one₀ (by positivity) ?_
    rw [div_le_one (sqrt_pos.mpr (b_pos _ _))]
    exact (W_le_one _ ht).trans ((sqrt_one).symm.trans_le (sqrt_le_sqrt hb))
  · intro i
    split <;> norm_num
  · intro i
    rw [sq_sqrt (b_pos _ _).le]
    exact b_le _ _

end LogRank.Square.Fast.Brook

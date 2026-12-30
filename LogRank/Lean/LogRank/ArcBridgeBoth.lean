module

public import LogRank.ArcReadMixed
public import LogRank.ArcSwapArray

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {Z : Type} [Fintype Z] {d h n : ℕ} {I : Type} [Fintype I]
    {a b : ℝ} {P M C U : Op Z d} {W : Bi Z d}

theorem factor_rate {P : Matrix I I ℝ} (ha : 0 ≤ a) (hp : Cost P a) (h : ℕ) :
    Cost (factor P h) (a^h) := by
  induction h with
  | zero => rw [factor_nil,pow_zero]; exact cost_base
  | succ h ih =>
    rw [factor_succ,pow_succ']
    exact hp.link ih ha _

theorem both_cuts (M U : Op Z d) (f : Coef Z d) (h n : ℕ) :
    both M U f h n = ∑ y, en (read M (cuts U f n y) h) := by
  rw [both,sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [en_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [read,Swap.dot_cuts,tailPair,mix_comm]

theorem both_moved (f : Coef Z d) (h n : ℕ)
    (he : C = M*P) (hp : Cost Pᵀ (a^2)) :
    both C U f h n ≤ (a^2)^h * both M U f h n := by
  rw [he,both_cuts,both_cuts,mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [read_reshape]
  exact factor_rate (sq_nonneg _) hp h _

theorem both_combined (f : Coef Z d) (h n : ℕ)
    (he : U = probePair M * Wᵀ) (hw : Cost W (b^2)) :
    both M U f h n ≤ (b^2)^n * both M U f (h+2*n) 0 := by
  induction n generalizing h with
  | zero => simp
  | succ n ih =>
    have hs : both M U f h (n+1) ≤ b^2 * both M U f (h+2) n := by
      rw [both_right,both_double,mul_sum]
      refine sum_le_sum fun x _ => ?_
      rw [mul_sum]
      refine sum_le_sum fun y _ => ?_
      have ht (v : Coef Z d) :
          testSlot U f v = W *ᵥ testSlot (probePair M) f v := by
        rw [he,testSlot_eq,testSlot_eq,transpose_mul,transpose_transpose,← mulVec_mulVec]
      rw [ht]
      exact hw _
    apply hs.trans
    rw [pow_succ' (b^2) n,mul_assoc,show h+2*(n+1) = h+2+2*n by omega]
    exact mul_le_mul_of_nonneg_left (ih _) (sq_nonneg _)

end LogRank.Square.Fast.Arc

module

public import LogRank.BrookChainGraft

/-! Composition bounds for every ordinary homogeneous coefficient. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Matrix Jet Compression
open scoped Classical
variable {I J L T : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype T]
    {m n h : ℕ}

namespace ChainBound
variable {K : Matrix I I ℝ} {M : Matrix I (I × I) ℝ} {w : I → ℝ} {a : ℝ}

theorem nil (K : Matrix I I ℝ) (M : Matrix I (I × I) ℝ) :
    ChainBound K (chain M 0) 1 := by
  let H : Matrix I (Tape I 0 × I) ℝ := Matrix.of fun i z => if i = z.2 then 1 else 0
  refine ⟨zero_le_one,?_,H,?_,?_⟩
  · intro x
    simp [chain, en_sum, mulVec, dotProduct, Fintype.sum_prod_type, ite_mul]
  · ext i ⟨t,o⟩
    simp [chain, H, Exchange.turn, Matrix.mul_apply, mul_ite]
  · intro x
    simp [H, en_sum, mulVec, dotProduct, Fintype.sum_prod_type, ite_mul]

theorem repeated (h : ChainBound K M a) (n : ℕ) : ChainBound K (chain M n) (a^n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact nil _ _
  | succ n ih =>
    rw [chain, pow_succ']
    exact h.put_right ih.nn (permuted_cost _ ih.forward)

theorem geometric (n : ℕ) :
    (∑ j : Fin (n+1), (8:ℝ)^j.val * 4^(n-j.val+1)) + 4^(n+1) = 8^(n+1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Nat.sub_zero, one_mul, Fin.val_succ,
      Nat.succ_sub_succ_eq_sub, pow_succ' (8:ℝ) _, mul_assoc, ← mul_sum]
    rw [pow_succ (4:ℝ) (n+1)]
    rw [pow_succ' (8:ℝ)] at ih
    linarith only [ih]

theorem assembled (h : ChainBound K M 4) {A : (j : Fin (n+1)) → BranchMap I j.val}
    (ha : ∀ j, ChainBound K (A j) (8^j.val)) :
    ChainBound K (assemble M n A) (8^(n+1)) := by
  unfold assemble
  refine (ChainBound.sum (f := fun j : Fin (n+1) => (8:ℝ)^j.val * 4^(n-j.val+1))
    univ (fun j => ?_)).neg.mono ?_
  · have hb := compose (joinTape I (show j.val + (n-j.val+1) = n+1 by omega))
      (ha j) (h.repeated (n-j.val+1))
    refine (hb.smul _).mono (mul_le_of_le_one_left hb.nn ?_)
    have hp : 1 ≤ ((n-j.val+1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos _
    rw [abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ hp
  · exact (le_add_of_nonneg_right (by positivity)).trans_eq (geometric n)

theorem inverse (h : ChainBound K M 4) (hw : Cost (diagonal w) 1)
    (he : ∃ E : Matrix I I ℝ, diagonal w * K = K * E ∧ Cost E 1) (n : ℕ) :
    ChainBound K (invChain M w n) (8^n) := by
  obtain ⟨E,he,hs⟩ := he
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [invChain_zero, pow_zero]
      exact nil _ _
    | succ n =>
      rw [invChain_succ]
      apply ChainBound.filter _ hw (E := E) (by rw [diagonal_transpose, he]) hs
      exact h.assembled (fun j => ih _ j.isLt)

theorem raw (h : ChainBound K M 4) (hw : Cost (diagonal w) 1)
    (he : ∃ E : Matrix I I ℝ, diagonal w * K = K * E ∧ Cost E 1) (n : ℕ) :
    ChainBound K (rawInv M w n) (8^(n+1)) :=
  h.assembled (fun j => h.inverse hw he j.val)

end ChainBound

end LogRank.Square.Fast.Brook

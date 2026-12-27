module

public import LogRank.PatternExposure

/-! Uniform upper bound for any prescribed induced pattern on a
fixed set of distinct positions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FourTree

open Finset Grid Signal LogRank.Positive
variable {n t m q N k u p d a : ℕ}

set_option synthInstance.maxSize 2048

def chance (m : ℕ) : ℝ := 2^m / 2^(m.choose 2)

theorem chance_pos (m : ℕ) : 0 < chance m := by unfold chance; positivity

theorem chance_succ (m : ℕ) : chance (m+1) = chance m * fee m := by
  have he : (m+1).choose 2 = m.choose 2 + m := by
    rw [Nat.choose_succ_succ,Nat.choose_one_right,add_comm]
  rw [chance,chance,fee,he,pow_add _ (m.choose 2),pow_succ _ m,div_mul_div_comm]

theorem alphabet_mono (h : t ≤ m) (n u : ℕ) : alphabet n t u ≤ alphabet n m u :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h))

theorem pattern_upper [Nonempty (Fin q)] (b : Layer m) (he : m ≤ 3^n*u)
    (hq : alphabet n m u ≤ q) :
    avg (fun z : Sample m n q => pattern b (directed z)) ≤ chance m := by
  induction m with
  | zero =>
    simp [pattern,avg_const,chance]
  | succ m ih =>
    have ht := (Nat.le_succ _).trans he
    have hu := (alphabet_mono (Nat.le_succ _) _ _).trans hq
    by_cases hm : m = 0
    · subst m
      simp [pattern,avg_const,chance]
    rw [chance_succ]
    exact (vertex_bound b ht (Nat.pos_of_ne_zero hm) hu).trans
      (mul_le_mul_of_nonneg_right (ih (tail b) ht hu) (fee_pos m).le)

theorem embedding_pattern [Nonempty (Fin q)] (b : Layer m) (he : m ≤ 3^n*u)
    (hq : alphabet n m u ≤ q) (l : Fin m ↪ Fin N) :
    avg (fun z : Sample N n q => pattern b (directed (z ∘ l))) ≤ chance m := by
  rw [avg_reindex l (fun z => pattern b (directed z))]
  exact pattern_upper b he hq

end LogRank.FourTree

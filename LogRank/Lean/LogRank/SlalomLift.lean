module

public import LogRank.SlalomPositions

/-! A common detector averages the position at which it reads the left word. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Slalom

open Finset Matrix Jet Moment Compression
open scoped Classical

open Match (shuffle av)
variable {H L Z : Type} [Fintype H] [Fintype L] [Fintype Z] {k : ℕ}
    {v z : H → ℝ} {Q : Matrix Z (H × L) ℝ}

def lift (Q : Matrix Z (H × L) ℝ) (k : ℕ) :
    Matrix (Word H k × Z) (Word H (k+1) × L) ℝ :=
  Matrix.of fun p a => shuffle
    (fun x => if Match.tail x = p.1 then Q p.2 (x 0, a.2) else 0) a.1

def slice (Q : Matrix Z (H × L) ℝ) (c : Word H k × Z → ℝ)
    (l : L) (x : Word H (k+1)) : ℝ :=
  ∑ j, Q j (x 0,l) * c (Match.tail x,j)

omit [Fintype L] in
theorem lift_transpose (Q : Matrix Z (H × L) ℝ) (c : Word H k × Z → ℝ)
    (x : Word H (k+1)) (l : L) :
    ((lift Q k)ᵀ *ᵥ c) (x,l) = shuffle (slice Q c l) x := by
  simp only [mulVec,dotProduct,transpose_apply,lift,Matrix.of_apply,shuffle,
    mul_comm _ (c _)]
  rw [Match.sum_av]
  apply Match.av_congr
  intro σ
  rw [Fintype.sum_prod_type]
  simp [slice,mul_comm]

theorem shuffle_bounded (F : Word H k → ℝ) : en (shuffle F) ≤ en F := by
  have hi : shuffle (shuffle F) = shuffle F :=
    Match.shuffle_invariant _ fun x σ => Match.shuffle_perm F x σ
  have hh := en_nn (F - shuffle F)
  rw [en_sub, ← hi] at hh
  have he : en (shuffle F) = F ⬝ᵥ shuffle F := by
    rw [en,Match.shuffle_pair,hi]
  rw [hi] at hh
  linarith

omit [Fintype L] [Fintype H] in
theorem slice_cons (c : Word H k × Z → ℝ) (l : L) (x : Word H k) (a : H) :
    slice Q c l (Match.cons a x) = (Qᵀ *ᵥ (fun j => c (x,j))) (a,l) := by
  simp only [slice, Match.cons_zero, Match.tail_cons, mulVec, dotProduct, transpose_apply]

theorem lift_short (hQ : Contractive Q) (k : ℕ) : Contractive (lift Q k) := by
  suffices hh : Contractive (lift Q k)ᵀ by simpa only [transpose_transpose] using hh.trans
  intro c
  change en _ ≤ en _
  have hh : en ((lift Q k)ᵀ *ᵥ c) = ∑ l, en (shuffle (slice Q c l)) := by
    simp only [en_sum,Fintype.sum_prod_type_right,lift_transpose]
  rw [hh]
  apply (sum_le_sum fun l _ => shuffle_bounded (slice Q c l)).trans
  simp only [en_sum, Match.sum_cons (g := k), slice_cons]
  rw [sum_comm]
  simp_rw [sum_comm (s := @univ L _) (t := @univ (Word H k) _)]
  rw [sum_comm]
  rw [Fintype.sum_prod_type]
  apply sum_le_sum
  intro x _
  have he := hQ.trans (fun j => c (x,j))
  change en _ ≤ en _ at he
  rw [en_sum, en_sum, Fintype.sum_prod_type] at he
  exact he

end LogRank.Slalom

module

public import LogRank.PatternStep

/-! Add a vertex while preserving the test on all older pairs.
Its dictionary only specifies the requested values of the old
rows on the new label. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FourTree

open Finset Grid Signal LogRank.Positive
variable {n t m q N k u p d a : ℕ}

set_option synthInstance.maxSize 2048

theorem extend_pattern (a : Rows t n q) (v : Vertex n q) (b : Layer (t+1))
    (ht : t ≤ 3^n*u) :
    avg (fun d => pattern b (directed (Fin.cons v (paired a d)))) ≤
      avg (fun d => pattern (tail b) (directed (paired a d))) *
      (((4:ℝ)^u)^(spent a a v.1).card / 2^t) := by
  let w (d : Dictionary t n q) := pattern (tail b) (directed (paired a d))
  let f (d : Dictionary t n q) := request a d v.1 (ask v a b)
  let g (p : Dictionary t n q × Refresh t n) := w p.1 * f p.1
  let e := (trade_twice (t := t) (spent a a v.1) v.1).toPerm
  have he : avg g = avg (fun p => g (e p)) :=
    (avg_equiv e (fun p => g (e p)) g (fun _ => rfl)).symm
  rw [avg_prod,avg_prod] at he
  have ho d r : w (change (spent a a v.1) v.1 d r) = w d := by unfold w; rw [old_graph]
  change avg (fun d => avg (fun _ : Refresh t n => w d * f d)) =
    avg (fun d => avg (fun r => w (change (spent a a v.1) v.1 d r) *
      f (change (spent a a v.1) v.1 d r))) at he
  simp only [avg_const,ho] at he
  simp only [pattern_step]
  change avg (fun d => w d * f d) ≤ avg w * _
  rw [he,← avg_mul_right]
  apply avg_le
  intro d
  rw [avg_mul_left]
  exact mul_le_mul_of_nonneg_left (request_bound a d v.1 (ask v a b) ht) (pattern_nn _ _)

theorem vertex_step (a : Rows t n q) (b : Layer (t+1)) (he : t ≤ 3^n*u)
    (ht : 0 < t) (hq : alphabet n t u ≤ q) :
    avg (fun v => avg (fun d => pattern b (directed (Fin.cons v (paired a d))))) ≤
      avg (fun d => pattern (tail b) (directed (paired a d))) * fee t := by
  let w (d : Dictionary t n q) := pattern (tail b) (directed (paired a d))
  apply (avg_le (fun v => extend_pattern a v b he)).trans
  rw [avg_prod]
  simp only [avg_const]
  rw [avg_mul_left]
  have hp : 0 ≤ avg w := div_nonneg (sum_nonneg fun _ _ => pattern_nn _ _) (by positivity)
  apply mul_le_mul_of_nonneg_left _ hp
  simp only [div_eq_mul_inv,avg_mul_right,fee]
  exact mul_le_mul_of_nonneg_right (spent_moment a a le_rfl ht hq) (by positivity)

theorem vertex_bound [Nonempty (Fin q)] (b : Layer (t+1)) (he : t ≤ 3^n*u)
    (ht : 0 < t) (hq : alphabet n t u ≤ q) :
    avg (fun z : Sample (t+1) n q => pattern b (directed z)) ≤
      avg (fun z : Sample t n q => pattern (tail b) (directed z)) * fee t := by
  rw [avg_cons,avg_equiv separate (fun a => avg fun v => pattern b (directed (Fin.cons v a)))
    (fun p : Rows t n q × Dictionary t n q =>
      avg (fun v => pattern b (directed (Fin.cons v (paired p.1 p.2))))) (fun _ => rfl),
    avg_equiv separate (fun z : Sample t n q => pattern (tail b) (directed z))
      (fun p : Rows t n q × Dictionary t n q =>
      pattern (tail b) (directed (paired p.1 p.2))) (fun _ => rfl),avg_prod,avg_prod,
    ← avg_mul_right]
  apply avg_le
  intro a
  rw [avg_comm (fun d v => pattern b (directed (Fin.cons v (paired a d))))]
  exact vertex_step a b he ht hq

end LogRank.FourTree

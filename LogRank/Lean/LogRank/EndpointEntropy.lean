module

public import LogRank.BothPayments

/-! Each true-to-false difference has two contributions.
One is linear in the smaller mass and the other is logarithmic
times that mass. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Corners

open Finset Real Saddle Paths
variable {X Y I : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {F : Matrix X Y ℝ} {f : X → Y → Bool} {b : Bool} {T : Potential X Y}
    {z : ℝ} {m n k h d : ℕ} {x x' : X} {y y' : Y}

open scoped Classical

variable {r : ℕ} {L : Set (Vec r)} {p p' q q' : Vec r}

variable {S : Potential X Y}

omit [Fintype X] [Fintype Y] in
theorem row_add (T S : Potential X Y) (c z : ℝ) (x x' y) :
    rowGap (addValue T S c) z x x' y = rowGap T z x x' y + rowGap S z x x' y := by
  unfold rowGap addValue
  ring

omit [Fintype X] [Fintype Y] in
theorem col_add (T S : Potential X Y) (c z : ℝ) (x y y') :
    colGap (addValue T S c) z x y y' = colGap T z x y y' + colGap S z x y y' := by
  unfold colGap addValue
  ring

theorem loss_reverse {u v : Fin n → ℝ} (z : ℝ) :
    loss z u v = loss (1-z) v u := by
  simp only [loss,sub_sub_cancel]
  exact sum_congr rfl fun i _ => by rw [add_comm]

theorem small_entropy (hz : 0 < z) (hh : z ≤ step r) : ent (1-z) + ent z ≤ 1/8 := by
  have h : z ≤ 1/1536 :=
    hh.trans (one_div_le_one_div_of_le (by norm_num) (by linarith [scale_pos r]))
  have ht := Signal.portion hz.le (show (0:ℝ) < 1/2^10 by norm_num)
  rw [one_div,Real.log_inv,Real.log_pow] at ht
  have he := ent_bound (by linarith : z < 1)
  norm_num at ht
  unfold ent at *
  linarith only [ht,he,h,hz,mul_le_mul_of_nonneg_left log_two_small hz.le]

def both (P : ∀ b, Pieces (colorMatrix f b) n) (c : ℝ) :=
  addValue (P true).estimate (P false).estimate c

variable {P : ∀ b, Pieces (colorMatrix f b) n} {c : ℝ}

theorem row_both (hp : ∀ b, Binary (P b)) (z : ℝ) (x x' y) (b : Bool) :
    rowGap (both P c) z x x' y =
      loss z (marks (P b) x y) (marks (P b) x' y) +
      loss z (marks (P (!b)) x y) (marks (P (!b)) x' y) := by
  rw [both,row_add,row_loss (hp true),row_loss (hp false)]
  cases b
  · exact add_comm _ _
  rfl

theorem col_both (hp : ∀ b, Binary (P b)) (z : ℝ) (x y y') (b : Bool) :
    colGap (both P c) z x y y' =
      loss z (marks (P b) x y) (marks (P b) x y') +
      loss z (marks (P (!b)) x y) (marks (P (!b)) x y') := by
  rw [both,col_add,col_loss (hp true),col_loss (hp false)]
  cases b
  · exact add_comm _ _
  rfl

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem change (hp : ∀ b, Binary (P b)) (z : ℝ) (h : f x y = b) (h' : f x' y' ≠ b) :
    loss z (marks (P b) x y) (marks (P b) x' y') +
      loss z (marks (P (!b)) x y) (marks (P (!b)) x' y') = ent (1-z) + ent z := by
  have hi : f x y ≠ !b := by simp [h]
  have hj : f x' y' = !b := by cases b <;> simp_all
  rw [mark_off h',loss_off (hp b) _ h,mark_off hi,
    loss_reverse (u := 0),loss_off (hp (!b)) _ hj,sub_sub_cancel]

end LogRank.Corners

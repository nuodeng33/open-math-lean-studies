module

public import LogRank.ParityBiasReset

/-! After the exchange, each column uses a separate vector of fair bits.
Only the bits on the overlapping leaves are fixed. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ParityGrid

open Finset Grid Signal FourTree LogRank.Positive
variable {t n q u : ℕ}

def pinned (c : Rows t n q) (w : Word n q) (i : Fin t) (j : Leaf n) (b : Bool) : Bool :=
  if j ∈ overlap c i then w j (c i j) else b

theorem reset_answer (c : Rows t n q) (w : Word n q) (r : Refresh t n) (i : Fin t) :
    address n q (reset c w r) (c i) = tree n (fun j => pinned c w i j (r i j)) := by
  simp only [address,reset_read,pinned]

theorem reset_average (c : Rows t n q) (w : Word n q) :
    avg (fun r : Refresh t n => ∏ i, sign (address n q (reset c w r) (c i))) =
      ∏ i, bias (pinned c w i) := by
  simp only [reset_answer]
  exact avg_pi (fun i (z : Leaf n → Bool) => sign (tree n (fun j => pinned c w i j (z j))))

theorem productMean_pinned (c : Rows t n q) :
    productMean (address n q) c = avg (fun w => ∏ i, bias (pinned c w i)) := by
  let g (p : Word n q × Refresh t n) := ∏ i, sign (address n q p.1 (c i))
  let e := (swapFresh_twice c).toPerm
  have he : avg g = avg (fun p => g (e p)) :=
    (avg_equiv e _ g (fun _ => rfl)).symm
  rw [avg_prod,avg_prod] at he
  change avg (fun w => avg (fun _ : Refresh t n => ∏ i, sign (address n q w (c i)))) =
    avg (fun w => avg (fun r : Refresh t n =>
      ∏ i, sign (address n q (reset c w r) (c i)))) at he
  simpa only [avg_const,reset_average,productMean] using he

theorem pinned_influence (c : Rows t n q) (w : Word n q) (i : Fin t) :
    (3:ℝ)^n * |bias (pinned c w i)| ≤ (overlap c i).card := by
  have h (j : Leaf n) : |avg (fun b => sign (pinned c w i j b))| ≤
      if j ∈ overlap c i then (1:ℝ) else 0 := by
    by_cases hj : j ∈ overlap c i
    · simp only [pinned,ite_eq_left hj,avg_const]
      cases hw : w j (c i j) <;> norm_num [sign]
    norm_num [pinned,hj,avg,Fintype.sum_bool,sign]
  have hm := (influence (pinned c w i)).trans (sum_le_sum (s := univ) fun j _ => h j)
  rwa [sum_boole,filter_mem_eq_inter,univ_inter] at hm

end LogRank.ParityGrid

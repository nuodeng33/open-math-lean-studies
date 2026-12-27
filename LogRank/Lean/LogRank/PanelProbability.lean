module

public import LogRank.ColumnExchange

/-! Integrate a fresh column and iterate the bound on the probability
that every entry of a directed panel is true. The row labels may be
fixed adversarially at the outset. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FourTree

open Finset Grid Signal LogRank.Positive
variable {n t m q N k u : ℕ}

def fee (t : ℕ) : ℝ := 2 / 2^t

theorem fee_pos (t : ℕ) : 0 < fee t := by unfold fee; positivity

theorem column_step (a : Rows t n q) (c : Rows m n q) (hm : m ≤ t)
    (he : t = 3^n*u) (ht : 0 < t) (hq : alphabet n t u ≤ q) :
    avg (fun y => avg (fun d => panel a d c * success a d y)) ≤
      avg (fun d => panel a d c) * fee t := by
  apply (avg_le (fun y => extend_column a c y he)).trans
  rw [avg_mul_left]
  have hp : 0 ≤ avg (fun d => panel a d c) :=
    div_nonneg (sum_nonneg fun _ _ => panel_nn _ _ _) (by positivity)
  apply mul_le_mul_of_nonneg_left _ hp
  simp only [div_eq_mul_inv,avg_mul_right,fee]
  exact mul_le_mul_of_nonneg_right (spent_moment a c hm ht hq) (by positivity)

theorem panel_cons (a : Rows t n q) (c : Rows m n q) (y : Label n q)
    (d : Dictionary t n q) : panel a d (Fin.cons y c) = panel a d c * success a d y := by
  rw [panel,Fin.prod_univ_succ,Fin.cons_zero]
  simp only [Fin.cons_succ]
  exact mul_comm _ _

theorem panel_price (a : Rows t n q) (hm : m ≤ t) (he : t = 3^n*u)
    (ht : 0 < t) (hq : alphabet n t u ≤ q) :
    avg (fun c : Rows m n q => avg (fun d => panel a d c)) ≤ fee t ^ m := by
  have hp := (alphabet_pos n u ht).trans_le hq
  let _ : Nonempty (Fin q) := ⟨⟨0,hp⟩⟩
  induction m with
  | zero => simp [panel,avg_const]
  | succ m ih =>
    rw [avg_cons]
    simp only [panel_cons]
    apply (avg_le (fun c => column_step a c (by omega : m ≤ t) he ht hq)).trans
    rw [avg_mul_right,pow_succ]
    exact mul_le_mul_of_nonneg_right (ih (by omega)) (fee_pos _).le

end LogRank.FourTree

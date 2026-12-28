module

public import LogRank.EvenPanel
public import LogRank.QueryGraft
public import LogRank.Growth

/-! Each gate queries children zero and two first. Their two returned
bits select one further child, with the output conversion performed
at the leaves of the third protocol. -/

@[expose] public section
set_option autoImplicit false
namespace LogRank.ParityGrid

open FourTree
variable {X Y : Type} {m : ℕ}

private theorem query_equal {f : X → Y → Bool} (hf : Computes f m) (b : Bool) :
    Computes (fun x y => decide (b = f x y)) m :=
  Queries.compose (n := 0) (g := fun a _ _ => decide (b = a)) hf
    (fun a => ⟨.leaf (decide (b = a)),rfl,le_rfl⟩)

theorem query_gate {a b c d : X → Y → Bool}
    (ha : Computes a m) (hb : Computes b m) (hc : Computes c m) (hd : Computes d m) :
    Computes (fun x y => gate (a x y) (b x y) (c x y) (d x y)) (m * 3) := by
  rw [show m * 3 = m + (m + m) by omega]
  apply Queries.compose (g := fun p x y => gate p (b x y) (c x y) (d x y)) ha
  intro p
  apply Queries.compose (g := fun s x y => gate p (b x y) s (d x y)) hc
  intro s
  by_cases he : p = s
  · simpa only [gate,ite_eq_left he] using query_equal hb p
  · simpa only [gate,ite_eq_right he] using query_equal hd s

theorem tree_protocol (n q : ℕ) : Computes (address n q) ((height q + 1) * 3^n) := by
  induction n with
  | zero =>
    rw [pow_zero,mul_one]
    have h : Computes (fun x : Fin q → Bool => fun y : Fin q => x y) (height q + 1) :=
      computes_column_count _ ((Fintype.card_range_le _).trans
        (by simpa only [Fintype.card_fin] using (lt_two_height q).le))
    exact h.pullInputs (fun x : Word 0 q => x Fin.elim0)
      (fun y : Label 0 q => y Fin.elim0)
  | succ n ih =>
    have h (i : Fin 4) := ih.pullInputs
      (fun x : Word (n+1) q => FourTree.sub x i)
      (fun y : Label (n+1) q => FourTree.sub y i)
    rw [pow_succ,← Nat.mul_assoc]
    exact query_gate (h 0) (h 1) (h 2) (h 3)

end LogRank.ParityGrid

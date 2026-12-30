module

public import LogRank.RelayCostPower
public import LogRank.RowCodesReduced

/-! Fixed words can return any Boolean function of the whole address.
Conjunction already gives the full tensor power of the original bit matrix. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.RelayCost

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y : Type} {s d : ℕ}

private theorem spike (i : Fin d) (b : Bool) :
    SlotTable.parity d (fun j => decide (j = i)) (fun _ => b) = b := by
  have h : (univ.filter fun j => j = i) = {i} := by ext j; simp
  cases b <;> simp [SlotTable.parity,h]

theorem subtable (f : X → Y → Bool) (s : ℕ) (hd : 0 < d)
    (z : (Fin s → Bool) ≃ Fin (2^s)) (g : (Fin s → Bool) → Bool) :
    ∃ (l : (Fin s → X) → Input X s d) (r : (Fin s → Y) → Input Y s d),
      ∀ x y, table f s d z (l x) (r y) = g (fun i => f (x i) (y i)) := by
  let i : Fin d := ⟨0,hd⟩
  refine ⟨fun x => (x,fun _ j => decide (j = i)),
    fun y => (y,fun t _ => g (z.symm t)),?_⟩
  intro x y
  simp only [table,Equiv.symm_apply_apply,spike]

theorem rank_power [Fintype X] [Fintype Y] (f : X → Y → Bool) (s : ℕ)
    (hd : 0 < d) (z : (Fin s → Bool) ≃ Fin (2^s)) :
    (commMatrix f).rank ^ s ≤ (commMatrix (table f s d z)).rank := by
  obtain ⟨l,r,he⟩ := subtable f s hd z (fun t => decide (∀ i, t i = true))
  have h : (commMatrix (table f s d z)).submatrix l r = power (commMatrix f) s := by
    ext x y
    simp only [submatrix_apply,commMatrix,he,decide_eq_true_eq,power,of_apply]
    split
    next h => simp [h]
    next h =>
      obtain ⟨i,hi⟩ := not_forall.mp h
      exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm
  exact (power_floor (commMatrix f) s).trans (h ▸ rank_submatrix_le _ l r)

theorem rank_floor [Fintype Y] (f : X → Y → Bool) (hs : 0 < s)
    (hd : 0 < d) (z : (Fin s → Bool) ≃ Fin (2^s)) :
    (commMatrix f).rank ≤ (commMatrix (table f s d z)).rank := by
  obtain ⟨l,r,he⟩ := subtable f s hd z (fun t => t ⟨0,hs⟩)
  have h : (commMatrix (table f s d z)).submatrix
      (fun x => l (fun _ => x)) (fun y => r (fun _ => y)) = commMatrix f := by
    ext x y
    simp only [submatrix_apply,commMatrix,he]
  exact h ▸ rank_submatrix_le _ _ _

end LogRank.RelayCost

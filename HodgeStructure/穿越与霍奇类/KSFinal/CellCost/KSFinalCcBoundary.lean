import KSFinalCcLayer

namespace KSFinal
noncomputable section
namespace CellCost
open Dyadic.Fermat Dyadic.Fermat.Letter

variable {a : ℕ}

theorem edge_add (S T : Word) (e : ℕ) :
    edge (S+T) e≤edge S e+edge T e := by
  rw [edge,edge,edge,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [diff_add]
  exact abs_add_le _ _

theorem due_add (a : ℕ) (S T : Word) :
    due a (S+T)≤due a S+due a T := by
  rw [due,due,due,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => edge_add S T i

theorem edge_atom (b : Bool) (e j : ℕ) (hj : j<2^e) :
    edge (atom (node b e j)) e=1 := by
  rw [edge,Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)]
  · cases b <;> simp [diff,atom]
  intro z _ hz
  cases b <;> simp [diff,atom,hz]

theorem due_atom {x : Letter} (hx : live a x) : due a (atom x)≤1 := by
  cases x with
  | half => simp [due,edge,diff,atom]
  | node b e j =>
    obtain ⟨he,hj⟩ := hx
    rw [due,Finset.sum_eq_single_of_mem e (Finset.mem_range.mpr (Nat.lt_succ_of_le he)),
      edge_atom b e j hj]
    intro r _ hr
    simp [edge,diff,atom,hr]

theorem due_le {S : Word} (hl : ∀ x∈S, live a x) : due a S≤S.card := by
  induction S using Multiset.induction_on with
  | empty => simp [due,edge,diff]
  | @cons x S ih =>
    obtain ⟨hx,hs⟩ := Multiset.forall_mem_cons.mp hl
    rw [Multiset.card_cons,← Multiset.singleton_add,Int.natCast_add,Int.natCast_one,add_comm _ 1]
    exact (due_add a (atom x) S).trans (add_le_add (due_atom hx) (ih hs))

end CellCost
end
end KSFinal

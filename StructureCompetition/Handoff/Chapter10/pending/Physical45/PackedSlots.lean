module

public import StructureCompetition.Physical45.RadialCounts

/-! Pack the nilpotent t and U coefficients into one polynomial without mixing adjacent layers. -/
@[expose] public section
namespace StructureCompetition.Physical45.Radial
open Set Filter Topology Transition45
noncomputable section

open Polynomial Marks45
open scoped Polynomial

def address (k : ℕ) := k/4 + 12*(k%4)

lemma packed_term (z : Marks45.Chart) {k : ℕ} (hk : k ≤ 44)
    (a : Marks45.Term) (h : a.weight ≤ 44) :
    nilTerm z k a = (a.apply X (X^12) 0 z).coeff (address k) := by
  have eq : (a.j < 4 ∧ k = 4*a.i + a.j) ↔ address k = a.i + 12*a.j := by
    unfold Marks45.Term.weight at h
    unfold address
    omega
  rw [nilTerm,Marks45.Term.apply,← pow_mul,← pow_add,coeff_C_mul,coeff_X_pow]
  simp only [eq]
  split <;> simp

lemma packed (z : Marks45.Chart) {k : ℕ} (hk : k ≤ 44)
    (p : Formula) (h : p.limit ≤ 44) :
    p.slot k 0 z = (p.apply X (X^12) 0 z).coeff (address k) := by
  rw [nil_slot,← Formula.expanded,nilSlot,sumTerms]
  have bound := fun a ha => (p.bound a ha).trans h
  generalize p.terms = l at bound ⊢
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,coeff_add,
      packed_term z hk a (bound a (List.mem_cons_self ..)),
      ih (fun b hb => bound b (List.mem_cons_of_mem _ hb))]

lemma packed_model (z : Marks45.Chart) (i : Fin 39) :
    model 0 z i = (output X (X^12) z).coeff (address (slot i)) := by
  have le : slot i ≤ 44 := by unfold slot;split <;> omega
  rw [model,packed z le outputForm output_limit.le,outputForm_eq]

lemma packed_shape (z : Marks45.Chart) (i : Fin 4) :
    shape 0 z i = (G X (X^12) z).coeff (4-i.val) := by
  have le : shapeSlot i ≤ 44 := by unfold shapeSlot;omega
  have he : address (shapeSlot i) = 4-i.val := by fin_cases i <;> rfl
  rw [shape,packed z le lowerForm (by rw [lower_limit];decide),lowerForm_eq,he]

end
end StructureCompetition.Physical45.Radial

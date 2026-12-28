module

public import StructureCompetition.Marks45.Agreement

/-!
# The zero table is the nilpotent truncation, with no division

NIL-SECANT-44-CHECK.md §§1,7 and NIL-PHYSICAL-44.md §3.
A raw term survives exactly in its own slot if the exponent of U
is below four. The pure component is ordinary evaluation at U = 0.
-/

@[expose] public section
namespace StructureCompetition.Marks45
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def nilTerm (z : Chart) (k : ℕ) (v : Term) :=
  if v.j < 4 ∧ k = 4*v.i+v.j then specialize 0 z v.scalar else 0

def nilSlot (p : Formula) (z : Chart) (k : ℕ) :=
  (p.terms.map (nilTerm z k)).sum

variable (z : Chart)

theorem nil_term (k : ℕ) (v : Term) :
    specialize 0 z (v.row k) = nilTerm z k v := by
  rw [Term.row,map_mul,reduce_zero,nilTerm]
  split <;> simp

theorem nil_slot (p : Formula) (k : ℕ) : p.slot k 0 z = nilSlot p z k := by
  simp only [Formula.slot,Formula.coefficient,nilSlot,map_list_sum,List.map_map]
  exact congrArg List.sum (List.map_congr_left fun _ _ => nil_term z k _)

theorem nil_pure_term (k : ℕ) (v : Term) :
    nilTerm z (4*k) v = (v.apply X 0 0 z).coeff k := by
  rcases v with ⟨i,j,w⟩
  cases j with
  | zero =>
    simp only [nilTerm,Term.apply,pow_zero,mul_one,coeff_C_mul,coeff_X_pow]
    simp only [show (0 < 4 ∧ 4*k=4*i+0) ↔ k=i by omega]
    split <;> simp
  | succ j =>
    have h : ¬(j+1 < 4 ∧ 4*k = 4*i+(j+1)) := by omega
    simp [nilTerm,Term.apply,h]

theorem nil_pure (p : Formula) (k : ℕ) :
    p.slot (4*k) 0 z = (p.apply X 0 0 z).coeff k := by
  rw [nil_slot,← Formula.expanded,nilSlot,sumTerms]
  generalize p.terms = l
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,
      coeff_add,nil_pure_term,ih]

theorem nil_model (i : Fin 39) : model 0 z i = nilSlot outputForm z (Physical45.slot i) :=
  nil_slot z _ _

theorem nil_factor (k : ℕ) : lowerForm.slot (4*k) 0 z = (G X 0 z).coeff k := by
  rw [nil_pure,lowerForm_eq]

end
end StructureCompetition.Marks45

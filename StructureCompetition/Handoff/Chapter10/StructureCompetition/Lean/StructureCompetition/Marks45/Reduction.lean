module

public import StructureCompetition.Marks45.Formula
public import StructureCompetition.Physical45.Scaled

/-!
# Polynomial reduction with the four independent table entries

NIL-PHYSICAL-44.md (1). A substitution of U⁴ never increases the
weighted degree 4i+j. Each recursion strictly lowers the U degree.
At the zero table the U⁴ multiples vanish.
-/

@[expose] public section
namespace StructureCompetition.Marks45
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def delta (k n : ℕ) : Symbol := if k = n then 1 else 0

def reduce (k : ℕ) (i j : ℕ) : Symbol :=
  match j with
  | 0 => delta k (4*i)
  | 1 => delta k (4*i+1)
  | 2 => delta k (4*i+2)
  | 3 => delta k (4*i+3)
  | m+4 => tabVar 0 * reduce k i (m+2) + tabVar 1 * reduce k i (m+1) +
      tabVar 2 * reduce k i m + tabVar 3 * reduce k (i+1) m
termination_by j

def Term.row (k : ℕ) (v : Term) := v.scalar*reduce k v.i v.j

def Formula.coefficient (f : Formula) (k : ℕ) : Symbol :=
  (f.terms.map (Term.row k)).sum

def Formula.slot (f : Formula) (k : ℕ) (s : TableEntries) (z : Chart) :=
  specialize s z (f.coefficient k)

theorem reduce_low (k i j : ℕ) (h : j < 4) :
    reduce k i j = delta k (4*i+j) := by
  interval_cases j <;> rw [reduce]
  rw [Nat.add_zero]

theorem reduce_zero (k i j : ℕ) (z : Chart) :
    specialize 0 z (reduce k i j) = if j < 4 ∧ k = 4*i+j then 1 else 0 := by
  rcases lt_or_ge j 4 with h|h
  · rw [reduce_low _ _ _ h]
    simp only [delta,h,true_and]
    split <;> simp
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm 4,reduce]
  simp [specialize,tabVar,MvPolynomial.eval_X,assign,show ¬ m+4 < 4 by omega]

end
end StructureCompetition.Marks45

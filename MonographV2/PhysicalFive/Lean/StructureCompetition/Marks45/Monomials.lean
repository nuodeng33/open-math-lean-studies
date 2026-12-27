module

public import StructureCompetition.Marks45.Reduction

/-!
# Physical interpretation of a single reduced monomial

NIL-PHYSICAL-44.md §1. The proof keeps the extracted coefficient
multiplied by its power of τ. This gives a polynomial identity at zero
as well as at every nonzero scale.
-/

@[expose] public section
namespace StructureCompetition.Marks45
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

variable {t U : ℝ[X]} {A B D μ : ℝ}

theorem Table.recursion (h : Table t U A B D μ) (i j : ℕ) :
    t^i*U^(j+4) =
      C A*(t^i*U^(j+2))+C B*(t^i*U^(j+1))+C D*(t^i*U^j)+C μ*(t^(i+1)*U^j) := by
  rw [pow_add U j 4,h.rule]
  ring

variable (a b c τ : ℝ) (k : ℕ) (z : Chart)

theorem low_entry {i j : ℕ} (h : j < 4) (hd : 4*i+j ≤ 44) :
    Physical45.entry a b c k ((Physical45.quartic a b c)^i*(C τ*X)^j) =
      τ^(k%4)*specialize (physicalTable a b c τ) z (reduce k i j) := by
  have hp : (4*i+j)/4 = i := by omega
  have hq : (4*i+j)%4 = j := by omega
  have eq : (Physical45.quartic a b c)^i*(C τ*X)^j =
      τ^j • Physical45.row (Physical45.quartic a b c) (4*i+j) := by
    have he := Physical45.scaled_eq (Physical45.quartic a b c) τ (4*i+j)
    rwa [Physical45.scaled,hp,hq] at he
  rw [eq,map_smul,Physical45.entry_row _ _ _ _ (by omega),smul_eq_mul,reduce_low _ _ _ h,delta]
  split
  · next he => rw [he,hq,map_one]
  rw [map_zero,mul_zero,mul_zero]

theorem entry_scale (r : ℝ) (p : ℝ[X]) :
    Physical45.entry a b c k (C r*p) = r*Physical45.entry a b c k p := by
  rw [← smul_eq_C_mul,map_smul,smul_eq_mul]

theorem physical_entry (i j : ℕ) (hd : 4*i+j ≤ 44) :
    Physical45.entry a b c k ((Physical45.quartic a b c)^i*(C τ*X)^j) =
      τ^(k%4)*specialize (physicalTable a b c τ) z (reduce k i j) := by
  induction j using Nat.strong_induction_on generalizing i with
  | ind j ih =>
    rcases lt_or_ge j 4 with h|h
    · exact low_entry a b c τ k z h hd
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_comm 4 m]
    have table : Table (Physical45.quartic a b c) (C τ*X)
        (-a*τ^2) (-b*τ^3) (-c*τ^4) (τ^4) := table_rule a b c τ
    rw [table.recursion i m,reduce]
    simp only [entry_scale,map_add]
    rw [ih (m+2) (by omega) i (by omega),ih (m+1) (by omega) i (by omega),
      ih m (by omega) i (by omega),ih m (by omega) (i+1) (by omega)]
    simp only [specialize,map_mul,tabVar,MvPolynomial.eval_X,assign,physicalTable]
    norm_num
    ring

end
end StructureCompetition.Marks45

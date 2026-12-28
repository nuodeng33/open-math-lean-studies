module

public import StructureCompetition.SignedGluing.ExampleFamily

/-!
# Exact degrees and weak membership for the examples

SIGNED-GLUING.md §3. Every coordinate vector has zero old terms.
The assertions about degrees are for complete real polynomials.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

theorem rows_cap {P : Prefix} (hh : P.h ≠ 0) (r : Rows) : (P.rows r).natDegree ≤ 16 := by
  obtain ⟨f,hf,g,hg,he⟩ := rows_single P hh r
  have ha := (bounded_V P _ he).trans (by decide : 12 ≤ 16)
  have hb := natDegree_mul_le (p:=f) (q:=g) |>.trans
    (Nat.add_le_add (bounded_U P _ hf) (bounded_U P _ hg))
  simpa only [sub_add_cancel] using (natDegree_add_le ..).trans (max_le ha hb)

theorem monic_extend {p q : ℝ[X]} {n : ℕ} (h : p.Monic) (d : p.natDegree = n)
    (e : q.natDegree < n) : (p+q).Monic ∧ (p+q).natDegree = n := by
  have hl := e.trans_eq d.symm
  exact ⟨h.add_of_left (degree_lt_degree hl),(natDegree_add_eq_left_of_natDegree_lt hl).trans d⟩

theorem diagonal_monic (P : Prefix) :
    (P.H+X^2-X).Monic ∧ (P.H+X^2-X).natDegree = 8 := by
  rw [add_sub_assoc]
  exact monic_extend (monic_H P) (degree_H P) (by compute_degree!)

theorem example_standard {η : ℝ} (hh : (examplePrefix η).h ≠ 0) (r z l m : ℝ) :
    StandardPair (exampleF η r z) (exampleG η r l m) := by
  let P := examplePrefix η
  have hd : (P.T^2).natDegree = 24 := by rw [natDegree_pow,degree_T]
  obtain ⟨ha,hb⟩ := diagonal_monic P
  have he : (P.T*(P.H+X^2-X)).natDegree = 20 := by
    rw [(monic_T P).natDegree_mul ha,degree_T,hb]
  obtain ⟨hf,df⟩ := monic_extend ((monic_T P).pow 2) hd
    ((rows_cap hh (upperRows r z)).trans_lt (by decide))
  obtain ⟨hg,dg⟩ := monic_extend ((monic_T P).mul ha) he
    ((rows_cap hh (lowerRows r l m)).trans_lt (by decide))
  rw [upper_exact,lower_exact]
  exact ⟨hf,df,hg,dg⟩

theorem example_weak {η : ℝ} (hh : (examplePrefix η).h ≠ 0) (r z l m : ℝ) :
    PairAt (examplePrefix η) (exampleF η r z) (exampleG η r l m) := by
  refine ⟨example_standard hh _ _ _ _,?_,frame_square hh _⟩
  rw [upper_exact,pow_two]
  exact Submodule.add_mem _ (mul_mem_mul (T_mem _) (T_mem _)) (rows_square hh _)

end
end StructureCompetition.SignedGluing

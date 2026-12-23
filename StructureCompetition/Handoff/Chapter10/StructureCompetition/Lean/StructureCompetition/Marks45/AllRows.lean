module

public import StructureCompetition.Marks45.Terms
public import StructureCompetition.Marks45.Monomials

/-!
# Every slot agrees with the corresponding ordinary readout

NIL-PHYSICAL-44.md §1. Use the weight bound before evaluating the
formal expressions. The same argument applies to the factor shape
and to the full product with its old readouts.
-/

@[expose] public section
namespace StructureCompetition.Marks45
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

variable (a b c τ : ℝ) (k : ℕ) (z : Chart)

theorem term_entry (v : Term) (hv : v.weight ≤ 44) :
    Physical45.entry a b c k
      (v.apply (Physical45.quartic a b c) (C τ*X) (physicalTable a b c τ) z) =
      τ^(k%4)*specialize (physicalTable a b c τ) z (v.row k) := by
  rw [Term.apply,entry_scale,physical_entry a b c τ k z v.i v.j hv,Term.row,map_mul]
  ring

theorem list_entry (l : List Term) (hl : ∀ v ∈ l, v.weight ≤ 44) :
    Physical45.entry a b c k
      (sumTerms (Physical45.quartic a b c) (C τ*X) (physicalTable a b c τ) z l) =
      τ^(k%4)*specialize (physicalTable a b c τ) z (l.map (Term.row k)).sum := by
  induction l with
  | nil => simp [sumTerms]
  | cons v l ih =>
    have hv := hl v (List.mem_cons_self ..)
    have hu := ih (fun u h => hl u (List.mem_cons_of_mem _ h))
    simp only [sumTerms,List.map_cons,List.sum_cons,map_add,mul_add] at *
    rw [term_entry a b c τ k z v hv,hu]

theorem formula_entry (f : Formula) (hf : f.limit ≤ 44) :
    Physical45.entry a b c k
      (f.apply (Physical45.quartic a b c) (C τ*X) (physicalTable a b c τ) z) =
      τ^(k%4)*f.slot k (physicalTable a b c τ) z := by
  rw [← Formula.expanded]
  exact list_entry a b c τ k z f.terms (fun v hv => (f.bound _ hv).trans hf)

theorem formula_active (hτ : τ ≠ 0) (f : Formula) (hf : f.limit ≤ 44) :
    (fun i => f.slot (Physical45.slot i) (physicalTable a b c τ) z) =
    Physical45.active a b c τ
      (f.apply (Physical45.quartic a b c) (C τ*X) (physicalTable a b c τ) z) := by
  funext i
  rw [Physical45.active,formula_entry a b c τ _ z f hf,
    mul_div_cancel_left₀ _ (pow_ne_zero _ hτ)]

end
end StructureCompetition.Marks45

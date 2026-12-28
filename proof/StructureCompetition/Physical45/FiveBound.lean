module
public import StructureCompetition.Physical45.FiveIdentified
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.ComputeDegree
@[expose] public section
namespace StructureCompetition.Physical45.Radial
noncomputable section
open Marks45 Polynomial
open scoped Polynomial
def markPoly : ℝ[X] := C (-169516944774372865191/22156126010621749194400:ℝ)*X^0+C (-1231354741146825635980191/35449801616994798711040000:ℝ)*X^1+C (23131464793146757153483/110780630053108745972000:ℝ)*X^2+C (40192066490546722531491/88624504042486996777600:ℝ)*X^3+C (-227427058937714511159/138475787566385932465:ℝ)*X^4+X^5
def candidate : Finset ℝ := markPoly.roots.toFinset
private theorem mark_eval (v : ℝ) : markPoly.eval v=marks5 v := by simp [markPoly,marks5]
private theorem polynomial_degree : markPoly.natDegree=5 := by unfold markPoly;compute_degree!
theorem candidate_spec (v : ℝ) : v∈candidate ↔ marks5 v=0 := by
  have ne : markPoly ≠ 0 := fun h => by simpa [h] using polynomial_degree
  simp [candidate,Polynomial.mem_roots ne,Polynomial.IsRoot,mark_eval]
theorem candidate_at_most : candidate.card≤5 := by
  rw [← polynomial_degree]
  exact markPoly.roots.toFinset_card_le.trans markPoly.card_roots'
abbrev ChartFiber := {z : Marks45.Chart // Incidence z fiveTarget}
def rootPair (z : ChartFiber) : ↥(candidate.powersetCard 2) := by
 classical
 refine ⟨{minus z.1,plus z.1},Finset.mem_powersetCard.mpr ⟨?_,?_⟩⟩
 · intro v hv
   simp only [Finset.mem_insert,Finset.mem_singleton] at hv
   apply (candidate_spec _).mpr
   exact (z.2.five_position ((position_roots z.2.roots.le).mpr hv.symm)).1
 · simp [Finset.card_insert_of_notMem,(position_order z.2.roots).ne]
theorem rootPair_injective : Function.Injective rootPair := by
 classical
 intro z q he
 have pairs : ({minus z.1,plus z.1}:Set ℝ)={minus q.1,plus q.1} := by
  have h := congrArg (fun s : Finset ℝ => (s:Set ℝ)) (congrArg Subtype.val he)
  simpa [rootPair] using h
 obtain h|h := Set.pair_eq_pair_iff.mp pairs
 · exact Subtype.ext (z.2.five_identified q.2 h.1 h.2)
 · have hz := position_order z.2.roots
   have hq := position_order q.2.roots
   rw [h.1,h.2] at hz
   exact (not_lt_of_ge hz.le hq).elim
/-- Global bound on the full physical central fiber, not the projected mark set.
No a priori bound or compactification of the other chart slots is used. -/
theorem physical_five_upper : Finite ChartFiber ∧ Nat.card ChartFiber ≤ 10 := by
 classical
 refine ⟨Finite.of_injective _ rootPair_injective,?_⟩
 apply (Nat.card_le_card_of_injective _ rootPair_injective).trans
 rw [Nat.card_eq_fintype_card,Fintype.card_coe,Finset.card_powersetCard]
 exact (Nat.choose_le_choose 2 candidate_at_most).trans (by decide)
#print axioms physical_five_upper
end
end StructureCompetition.Physical45.Radial


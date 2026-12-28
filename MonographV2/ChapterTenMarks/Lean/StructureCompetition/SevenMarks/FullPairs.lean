module

public import StructureCompetition.SevenMarks.Regular

/-! SEVEN-MARK-BOUND-CHECK. The union over all partners is finite and has at most seven marks and 21 unordered pairs. -/
@[expose] public section
namespace StructureCompetition.SevenMarks
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open StructureCompetition.SignedGluing
open scoped Polynomial
noncomputable section

def Data.members (d : Data) := {m | ∃ n, d.full m n ∨ d.full n m}

def Data.partners (d : Data) : Set (Set Marking) := {S | ∃ m n, d.full m n ∧ S = {m,n}}

variable (d : Data)

theorem Data.members_sub : d.members ⊆ d.curve.usable := by
  rintro m ⟨n,h|h⟩
  · exact h.usable.1
  exact h.usable.2

theorem Data.partners_sub : d.partners ⊆ d.curve.pairs := by
  rintro S ⟨m,n,h,rfl⟩
  have hd := h.2.2.1
  have ne : m ≠ n := fun eq => hd (congrArg Prod.fst eq)
  refine ⟨Set.insert_subset h.usable.1 (Set.singleton_subset_iff.mpr h.usable.2),?_,?_⟩
  · simp [ne]
  intro x hx z hz eq
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx hz
  rcases hx with rfl|rfl <;> rcases hz with rfl|rfl
  · rfl
  · exact (hd eq).elim
  · exact (hd eq.symm).elim
  rfl

theorem Data.full_bounds (hh : d.P.h ≠ 0) :
    (d.actual.Finite → d.actual.ncard ≤ 7) ∧
    (d.curve.markings.Finite → d.curve.markings.ncard ≤ 7) ∧
    d.members.Finite ∧ d.members.ncard ≤ 7 ∧ d.partners.Finite ∧ d.partners.ncard ≤ 21 := by
  have v := d.valid hh
  have f := Curve.usable_finite v
  obtain ⟨g,k⟩ := Curve.pair_bound v
  exact ⟨fun a => (seven_bound d hh a).1,Curve.marking_bound v,
    f.subset d.members_sub,(Set.ncard_le_ncard d.members_sub f).trans (Curve.usable_bound v),
    g.subset d.partners_sub,(Set.ncard_le_ncard d.partners_sub g).trans k⟩

end
end StructureCompetition.SevenMarks

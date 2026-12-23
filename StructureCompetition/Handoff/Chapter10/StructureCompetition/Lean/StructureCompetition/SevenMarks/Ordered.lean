module

public import StructureCompetition.SevenMarks.Ordering

/-! SEVEN-MARK-BOUND-CHECK. Representatives with either ordering give the same regularity test. -/
@[expose] public section
namespace StructureCompetition.SevenMarks
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open StructureCompetition.SignedGluing
open scoped Polynomial
noncomputable section

def Data.orderedFull (d : Data) (m n : Marking) :=
  m ∈ d.curve.markings ∧ n ∈ d.curve.markings ∧ m.1 ≠ n.1 ∧
  ∃ (a e : Bool) (L : Source →L[ℝ] Target),
    HasFDerivAt (d.programMap (side m) (side n)) L
      (rechart (a && !side m) (e && !side n) (centerPoint m n)) ∧
    Function.Injective L

variable {d : Data} {m n : Marking}

theorem Data.ordered_full_iff : d.orderedFull m n ↔ d.full m n := by
  constructor
  · rintro ⟨hm,hn,hd,a,e,L,hL,inj⟩
    let r := rechart (a && !side m) (e && !side n)
    let R := r.toContinuousLinearMap
    have hR : HasFDerivAt (⇑r) R (centerPoint m n) := R.hasFDerivAt
    have dr := hL.comp (centerPoint m n) hR
    change HasFDerivAt (d.programMap (side m) (side n) ∘
      (rechart (a && !side m) (e && !side n))) (L.comp R) (centerPoint m n) at dr
    rw [rechart_program] at dr
    exact ⟨hm,hn,hd,L.comp R,dr,inj.comp (rechart_injective _ _)⟩
  rintro ⟨hm,hn,hd,L,hL,inj⟩
  exact ⟨hm,hn,hd,false,false,L,hL,inj⟩

end
end StructureCompetition.SevenMarks

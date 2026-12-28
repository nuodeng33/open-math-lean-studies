module

public import StructureCompetition.SignedGluing.FiveNormal

/-!
# An open algebraic test for the recovered history

FIVE-JOINT.md §1 and SIGNED-GLUING.md §2. On actual readouts the
nonzero tested determinant is exactly the residue h of the recovered
prefix. This step does not require a bound on any operand.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def Regular (f g : ℝ[X]) :=
  f.coeff 24 ≠ 0 ∧ g.coeff 8 ≠ 0 ∧
    logDrops 24 (trialFirst f) ≠ (3:ℝ) • logDrops 8 (trialOctic f g) ∧
    (solveTable (trialFirst f) (trialOctic f g)).res ≠ 0

variable {P : Prefix} {f g : ℝ[X]}

theorem WeakPoint.regular (h : WeakPoint P f g) (hh : P.h ≠ 0) : Regular f g := by
  rw [Regular,h.normal.1,h.normal.2,h.table,P.table_res]
  exact ⟨h.standard.topF.trans_ne one_ne_zero,h.oct.2.trans_ne one_ne_zero,
    h.obstruction hh,hh⟩

theorem FiveReadout.recovered (h : FiveReadout f g) (hr : Regular f g) :
    (trialPrefix f g).h ≠ 0 ∧ MarkValue (trialPrefix f g) (trialFirst f) ∧
      trialOctic f g-(trialPrefix f g).H ∈ early ∧
      residue (trialPrefix f g) = testResidue g := by
  obtain ⟨hn,ht,hc,h₈,he⟩ := h.normal
  obtain ⟨P,hp,hg⟩ := (five_history ht hc h₈ hr.2.2.1).mp hn
  have hw := mark_weak hp hg
  have hh := hr.2.2.2
  rw [hw.table,P.table_res] at hh
  rw [trialPrefix,hw.recovered hh]
  exact ⟨hh,hp,hg,(octic_residue hg).symm.trans he⟩

end
end StructureCompetition.SignedGluing

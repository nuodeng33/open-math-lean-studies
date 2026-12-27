module

public import StructureCompetition.Marks45.NilChange

/-!
# Positive gap in place of the second symmetric root coordinate

NIL-PHYSICAL-44.md §3. A single ordering p > q is used. The
polynomial chart map itself remains defined at zero gap.
-/

@[expose] public section
namespace StructureCompetition.Marks45
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def withLast (z : Chart) (x : ℝ) : Chart :=
  (z.1,z.2.1,z.2.2.1,z.2.2.2.1,x)

def positiveGap (z : Chart) := 0 < z.2.2.2.2

def fromGap (d : Chart) :=
  withLast d ((d.2.2.2.1^2-d.2.2.2.2^2)/4)

def toGap (z : Chart) := withLast z (√(discriminant z))

theorem withLast_id (z : Chart) : withLast z z.2.2.2.2 = z := rfl

theorem withLast_last (z : Chart) (x y : ℝ) :
    withLast (withLast z x) y = withLast z y := rfl

theorem fromGap_disc (d : Chart) : discriminant (fromGap d) = d.2.2.2.2^2 := by
  unfold discriminant fromGap withLast
  dsimp only
  ring

theorem from_gap_pos {d : Chart} (h : positiveGap d) : 0 < discriminant (fromGap d) := by
  rw [fromGap_disc]
  exact sq_pos_of_pos h

theorem to_gap_pos {z : Chart} (h : 0 < discriminant z) : positiveGap (toGap z) :=
  Real.sqrt_pos.mpr h

theorem gap_positions {d : Chart} (h : positiveGap d) :
    plus (fromGap d) = (d.2.2.2.1+d.2.2.2.2)/2 ∧
    minus (fromGap d) = (d.2.2.2.1-d.2.2.2.2)/2 := by
  rw [plus,minus,fromGap_disc,Real.sqrt_sq (le_of_lt h)]
  exact ⟨rfl,rfl⟩

theorem gap_inverse {d : Chart} (h : positiveGap d) : toGap (fromGap d) = d := by
  rw [toGap,fromGap_disc,Real.sqrt_sq (le_of_lt h)]
  rfl

theorem disc_inverse {z : Chart} (h : 0 < discriminant z) : fromGap (toGap z) = z := by
  have he : (z.2.2.2.1^2-(√(discriminant z))^2)/4 = z.2.2.2.2 := by
    rw [Real.sq_sqrt h.le,discriminant]
    ring
  exact congrArg (withLast z) he

end
end StructureCompetition.Marks45

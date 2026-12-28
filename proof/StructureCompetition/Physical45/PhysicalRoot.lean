module

public import StructureCompetition.Physical45.Shape
public import StructureCompetition.Physical45.Actual
public import StructureCompetition.Marks45.Agreement

/-! NIL-PHYSICAL-44. Actual roots of the interpolated table, with separation in ordinary degree-20 coefficients. -/
@[expose] public section
namespace StructureCompetition.Physical45
open Polynomial IsolatedGaps
open scoped Polynomial
noncomputable section

open Marks45

namespace Center
variable (y : Center) {P : Ambient} {r τ : ℝ} {z : Chart}

def tableAt (τ : ℝ) := physicalTable y.a y.b y.c τ

def isRoot (P : Ambient) (r : ℝ) (z : Chart) :=
  model (y.tableAt (y.scale P r)) z = (y.ordinaryPair P r).2

def lower (τ : ℝ) (z : Chart) := G y.t (C τ*X) z

lemma observed (τ : ℝ) (z : Chart) :
    shape (y.tableAt τ) z = y.proj4 (y.lower τ z) := by
  funext i
  exact shape_physical y.a y.b y.c τ z i

lemma lower_head (τ : ℝ) (z : Chart) : Marks45.Head 20 (y.lower τ z) :=
  (physical_output y.a y.b y.c τ z).1

theorem separated_factors {x z : Chart} {δ : ℝ}
    (h : δ < dist (shape (y.tableAt τ) x) (shape (y.tableAt τ) z)) :
    δ / (‖y.observe‖ + 1) < dist (factor (y.lower τ x)) (factor (y.lower τ z)) := by
  rw [y.observed,y.observed] at h
  exact y.factor_separated (y.lower_head τ _).cap (y.lower_head τ _).cap h

theorem root_iff (hτ : y.scale P r ≠ 0) : y.isRoot P r z ↔ y.agrees P r z := by
  rw [isRoot,tableAt,model_physical _ _ _ hτ]
  rfl

theorem root_exact (hτ : y.scale P r ≠ 0) (hl : lead P r ≠ 0) (hs : Strict z)
    (he : y.isRoot P r z) : (y.raw P r).natDegree = 44 ∧
      ∃ R, PencilSelection.Program PencilSelection.initial 7 R ∧ y.raw P r ∈ R :=
  y.actual_program hl hτ hs ((y.root_iff hτ).mp he)

end Center

end
end StructureCompetition.Physical45

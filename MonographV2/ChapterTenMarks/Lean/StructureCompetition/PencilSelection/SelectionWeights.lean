module

public import StructureCompetition.PencilSelection.ConeRule

/-!
# Interpolation weights and all polynomial data of a selection

PENCIL-SELECTION.md §3. Besides the four inputs and both
low adjustments, keep the exact old readouts for the two marks.
The interpolation coefficients are in the original monic units.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open scoped ContDiff


def Selection.weights (s : Selection) : Fin 5 → ℝ :=
  ![s.x,s.y,(s.x-s.y)⁻¹,s.x/(s.x-s.y),s.y/(s.x-s.y)]

def Selection.oldX (s : Selection) (F G : ℝ[X]) :=
  F+s.d+C s.x*(G+s.e)-s.p.prod

def Selection.oldY (s : Selection) (F G : ℝ[X]) :=
  F+s.d+C s.y*(G+s.e)-s.q.prod

def Selection.data (s : Selection) (F G : ℝ[X]) : Fin 8 → ℝ[X] :=
  ![s.d,s.e,s.p.left,s.p.right,s.q.left,s.q.right,s.oldX F G,s.oldY F G]

variable {P : Prefix} {F G : ℝ[X]} {R : ℝ} {s : Selection} {v : Pair}

theorem SelectsAt.interpolate (h : SelectsAt P F G R v s) :
    let A := s.p.prod+s.oldX F G
    let B := s.q.prod+s.oldY F G
    C (s.weights 3)*B - C (s.weights 4)*A = F+s.d ∧
      C (s.weights 2)*(A-B) = G+s.e := by
  have hn := sub_ne_zero.mpr h.distinct
  have hi : C (s.x-s.y)⁻¹ * (C s.x-C s.y) = (1:ℝ[X]) := by
    rw [← map_sub,← map_mul,inv_mul_cancel₀ hn,map_one]
  dsimp only [Selection.oldX,Selection.oldY]
  rw [add_sub_cancel,add_sub_cancel]
  constructor
  · change C (s.x/(s.x-s.y))*_ - C (s.y/(s.x-s.y))*_ = _
    rw [div_eq_mul_inv,div_eq_mul_inv,map_mul,map_mul]
    linear_combination (F+s.d)*hi
  change C (s.x-s.y)⁻¹*_ = _
  linear_combination (G+s.e)*hi

theorem SelectsAt.data_degree (h : SelectsAt P F G R v s) (i : Fin 8) :
    (s.data F G i).natDegree ≤ 12 := by
  fin_cases i
  · exact (low_bounded P _ h.low1).trans (by decide)
  · exact (low_bounded P _ h.low2).trans (by decide)
  · exact bounded_V P _ h.first.left
  · exact bounded_V P _ h.first.right
  · exact bounded_V P _ h.second.left
  · exact bounded_V P _ h.second.right
  · exact bounded_V P _ h.first.old
  exact bounded_V P _ h.second.old

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {a : Z} {f : Z → Selection}

theorem AnalyticSelection.weights (h : AnalyticSelection f a) (hn : (f a).x ≠ (f a).y)
    (i : Fin 5) : ContDiffAt ℝ ω (fun z => (f z).weights i) a := by
  have ht := sub_ne_zero.mpr hn
  fin_cases i
  · exact h.x
  · exact h.y
  · exact (h.x.sub h.y).inv ht
  · exact h.x.div (h.x.sub h.y) ht
  exact h.y.div (h.x.sub h.y) ht

theorem AnalyticSelection.data (h : AnalyticSelection f a) (F G : ℝ[X]) (i : Fin 8) :
    AnalyticRows (fun z => (f z).data F G i) a := by
  fin_cases i
  · exact h.d
  · exact h.e
  · exact h.p.left
  · exact h.p.right
  · exact h.q.left
  · exact h.q.right
  · exact (((AnalyticRows.const F).add h.d).add
      (((AnalyticRows.const G).add h.e).scale h.x)).sub (h.p.left.mul h.p.right)
  exact (((AnalyticRows.const F).add h.d).add
    (((AnalyticRows.const G).add h.e).scale h.y)).sub (h.q.left.mul h.q.right)

end
end StructureCompetition.PencilSelection

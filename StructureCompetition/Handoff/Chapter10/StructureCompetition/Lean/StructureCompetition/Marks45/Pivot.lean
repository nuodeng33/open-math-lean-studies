module

public import StructureCompetition.Marks45.Residual

/-!
# Explicit inversion of the fourth-product pivot

QUARTIC-DIRECTIONS-44.md §1. The shift is d t + e U + f U².
Only d requires division. The denominator is the negative of the
determinant of the three columns tJ, UJ, U²J modulo E and H.
-/

@[expose] public section
namespace StructureCompetition.Marks45
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def adjust (t U : ℝ[X]) (d e f : ℝ) := C d*t+C e*U+C f*U^2

def solveD (w : Eleven) (x y z : ℝ) :=
  (shiftSq w*x+shiftU w*y-z)/pivot w

theorem solve_rows {w : Eleven} (hp : pivot w ≠ 0) (x y z : ℝ) :
    let d := solveD w x y z
    let e := x-(shiftU w-w 0)*d
    let f := y-(shiftSq w-w 3)*d
    (shiftU w-w 0)*d+e = x ∧
    (shiftSq w-w 3)*d+f = y ∧
    -w 6*d+shiftSq w*e+shiftU w*f = z := by
  dsimp only
  refine ⟨by ring,by ring,?_⟩
  have hd : pivot w*solveD w x y z = shiftSq w*x+shiftU w*y-z :=
    mul_div_cancel₀ _ hp
  unfold pivot at hd
  linarith only [hd]

variable {t U : ℝ[X]} {A B D μ : ℝ}

theorem Table.adjusted (h : Table t U A B D μ) (d e f : ℝ) :
    adjust t U d e f ∈ early :=
  early.add_mem (early.add_mem (mul_C_mem _ h.quartic)
    (mul_C_mem _ h.linear)) (mul_C_mem _ h.square)

theorem Table.columns (h : Table t U A B D μ) (w : Eleven) (d e f : ℝ) :
    adjust t U d e f * J t U w -
      rows t U ((shiftU w-w 0)*d+e) ((shiftSq w-w 3)*d+f)
        (-w 6*d+shiftSq w*e+shiftU w*f) ∈ third t U w := by
  have he : adjust t U d e f * J t U w -
      rows t U ((shiftU w-w 0)*d+e) ((shiftSq w-w 3)*d+f)
        (-w 6*d+shiftSq w*e+shiftU w*f) =
      C d*H t U w+C (shiftU w*e)*U^2+C (shiftSq w*f)*U^4 := by
    simp only [adjust,J,rows,H,map_mul,map_sub,map_add,map_neg]
    ring
  rw [he]
  let R := third t U w
  exact R.add_mem (R.add_mem (mul_C_mem _ (new_mem _ _))
    (old_mem (mul_C_mem _ h.square))) (old_mem (mul_C_mem _ h.power))

theorem Table.invert (h : Table t U A B D μ) {w : Eleven} (hp : pivot w ≠ 0)
    (x y z : ℝ) : ∃ u ∈ early, u*J t U w-rows t U x y z ∈ third t U w := by
  let d := solveD w x y z
  let e := x-(shiftU w-w 0)*d
  let f := y-(shiftSq w-w 3)*d
  have he := h.columns w d e f
  obtain ⟨h₁,h₂,h₃⟩ := solve_rows hp x y z
  unfold e f d at he
  rw [h₁,h₂,h₃] at he
  exact ⟨_,h.adjusted d e f,he⟩

end
end StructureCompetition.Marks45

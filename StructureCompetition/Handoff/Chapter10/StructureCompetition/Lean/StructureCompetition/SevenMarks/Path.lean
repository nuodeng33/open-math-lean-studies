module

public import StructureCompetition.SevenMarks.AxialCount

/-!
# Velocity of an ordered square root along a differentiable path

SEVEN-MARK-BOUND-CHECK.md §2. Differentiate the actual six square
rows including the variation of the real position.
-/

@[expose] public section
namespace StructureCompetition.SevenMarks
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open StructureCompetition.SignedGluing
open scoped Polynomial
noncomputable section

def PathAt (f : ℝ → Quad) (t : ℝ) :=
  DifferentiableAt ℝ (fun x => (f x).a) t ∧ DifferentiableAt ℝ (fun x => (f x).b) t ∧
  DifferentiableAt ℝ (fun x => (f x).c) t ∧ DifferentiableAt ℝ (fun x => (f x).d) t

def slope (f : ℝ → Quad) (t : ℝ) : Quad :=
  ⟨deriv (fun x => (f x).a) t, deriv (fun x => (f x).b) t,
    deriv (fun x => (f x).c) t,deriv (fun x => (f x).d) t⟩

variable {f : ℝ → Quad} {t : ℝ}

theorem PathAt.square (h : PathAt f t) (s : Axes) (i : Fin 6) :
    HasDerivAt (fun x => Q s (f x) i) (tangent s (f t) (slope f t) i) t := by
  obtain ⟨ha,hb,hc,hd⟩ := h
  have a := ha.hasDerivAt
  have b := hb.hasDerivAt
  have c := hc.hasDerivAt
  have d := hd.hasDerivAt
  simp_rw [six_Q]
  fin_cases i <;> simp [tangent,cross,polar,rowsVector,slope]
  · convert a.pow 2 using 1
    ring
  · convert (a.const_mul (2:ℝ)).mul c using 1
    ring
  · convert (a.const_mul (2:ℝ)).mul d using 1
    ring
  · convert ((b.const_mul (2:ℝ)).mul c).sub ((b.pow 2).const_mul s.1) using 1
    ring
  · convert ((b.const_mul (2:ℝ)).mul d).sub ((b.pow 2).const_mul s.2.1) using 1
    ring
  convert ((c.const_mul (2:ℝ)).mul d).sub ((b.pow 2).const_mul s.2.2) using 1
  ring

end
end StructureCompetition.SevenMarks

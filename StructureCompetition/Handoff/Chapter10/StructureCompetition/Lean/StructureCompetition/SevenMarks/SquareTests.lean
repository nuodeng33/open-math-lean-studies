module

public import StructureCompetition.SignedGluing.UnsignedSharp

/-!
# Division-free marking identities for all six square rows

SEVEN-MARK-BOUND-CHECK.md §1. The prefix guard h ≠ 0 is used
only in the scalar D. The first three rows of a candidate square
can all vanish simultaneously.
-/

@[expose] public section
namespace StructureCompetition.SevenMarks
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open StructureCompetition.SignedGluing
open scoped Polynomial
noncomputable section

def Q (s : Axes) (z : Quad) := rowsVector (polar s.1 s.2.1 s.2.2 z z)
def cross (s : Axes) (z d : Quad) := rowsVector (polar s.1 s.2.1 s.2.2 z d)

def D (s : Axes) (r : Six) := (2*s.2.2)⁻¹ * (r 1*r 2-2*r 0*r 5)
def left (s : Axes) (r : Six) := r 0*r 3+s.1*D s r
def right (s : Axes) (r : Six) := r 0*r 4+s.2.1*D s r

def Ra (s : Axes) (r : Six) := left s r ^ 2-r 1 ^ 2 * D s r
def Rb (s : Axes) (r : Six) := right s r ^ 2-r 2 ^ 2 * D s r
def C₆ (s : Axes) (r : Six) := r 1*right s r-r 2*left s r

variable {s : Axes}

theorem six_Q (s : Axes) (z : Quad) :
    Q s z = ![z.a^2,2*z.a*z.c,2*z.a*z.d,2*z.b*z.c-s.1*z.b^2,
      2*z.b*z.d-s.2.1*z.b^2,2*z.c*z.d-s.2.2*z.b^2] := by
  funext i
  fin_cases i <;> simp [Q,polar,rowsVector] <;> ring

theorem square_D (h : s.2.2 ≠ 0) (z : Quad) : D s (Q s z) = (z.a*z.b)^2 := by
  rw [six_Q]
  simp [D]
  field_simp
  ring

theorem square_left (h : s.2.2 ≠ 0) (z : Quad) :
    left s (Q s z) = Q s z 1 * (z.a*z.b) := by
  rw [left,square_D h,six_Q]
  simp
  ring

theorem square_right (h : s.2.2 ≠ 0) (z : Quad) :
    right s (Q s z) = Q s z 2 * (z.a*z.b) := by
  rw [right,square_D h,six_Q]
  simp
  ring

theorem square_tests (h : s.2.2 ≠ 0) (z : Quad) :
    Ra s (Q s z) = 0 ∧ Rb s (Q s z) = 0 ∧ C₆ s (Q s z) = 0 := by
  simp only [Ra,Rb,C₆,square_left h,square_right h,square_D h]
  constructor
  · ring
  constructor <;> ring

end
end StructureCompetition.SevenMarks

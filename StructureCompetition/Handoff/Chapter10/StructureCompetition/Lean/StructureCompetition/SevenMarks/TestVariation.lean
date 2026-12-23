module

public import StructureCompetition.SevenMarks.Curve

/-!
# First-order variations of all three necessary tests

SEVEN-MARK-BOUND-CHECK.md §1. Apply the product rule before any
row division. The common direction is twice the polarization, including
at repeated arms and at the projective position at infinity.
-/

@[expose] public section
namespace StructureCompetition.SevenMarks
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open StructureCompetition.SignedGluing
open scoped Polynomial
noncomputable section

def dD (s : Axes) (r w : Six) :=
  (2*s.2.2)⁻¹*(r 1*w 2+w 1*r 2-2*(r 0*w 5+w 0*r 5))
def dLeft (s : Axes) (r w : Six) :=
  r 0*w 3+w 0*r 3+s.1*dD s r w
def dRight (s : Axes) (r w : Six) :=
  r 0*w 4+w 0*r 4+s.2.1*dD s r w

def dRa (s : Axes) (r w : Six) :=
  2*left s r*dLeft s r w - ((r 1)^2*dD s r w+2*r 1*w 1*D s r)
def dRb (s : Axes) (r w : Six) :=
  2*right s r*dRight s r w - ((r 2)^2*dD s r w+2*r 2*w 2*D s r)
def dC₆ (s : Axes) (r w : Six) :=
  (r 1*dRight s r w+w 1*right s r)-(r 2*dLeft s r w+w 2*left s r)

def tangent (s : Axes) (z d : Quad) := (2:ℝ) • cross s z d

variable {s : Axes}

theorem tangent_D (h : s.2.2 ≠ 0) (z d : Quad) :
    dD s (Q s z) (tangent s z d) = 2*(z.a*z.b)*(z.a*d.b+d.a*z.b) := by
  simp [dD,Q,tangent,cross,rowsVector,polar]
  field_simp
  ring

theorem tangent_left (h : s.2.2 ≠ 0) (z d : Quad) :
    dLeft s (Q s z) (tangent s z d) =
      Q s z 1*(z.a*d.b+d.a*z.b)+tangent s z d 1*(z.a*z.b) := by
  rw [dLeft,tangent_D h]
  simp [Q,tangent,cross,rowsVector,polar]
  ring

theorem tangent_right (h : s.2.2 ≠ 0) (z d : Quad) :
    dRight s (Q s z) (tangent s z d) =
      Q s z 2*(z.a*d.b+d.a*z.b)+tangent s z d 2*(z.a*z.b) := by
  rw [dRight,tangent_D h]
  simp [Q,tangent,cross,rowsVector,polar]
  ring

theorem tangent_tests (h : s.2.2 ≠ 0) (z d : Quad) :
    dRa s (Q s z) (tangent s z d) = 0 ∧ dRb s (Q s z) (tangent s z d) = 0 ∧
      dC₆ s (Q s z) (tangent s z d) = 0 := by
  simp only [dRa,dRb,dC₆,tangent_left h,tangent_right h,tangent_D h,
    square_left h,square_right h,square_D h]
  constructor
  · ring
  constructor <;> ring

end
end StructureCompetition.SevenMarks

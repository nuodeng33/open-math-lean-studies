module

public import StructureCompetition.SevenMarks.Leading

/-!
# Affine rows and the prescribed projective point at infinity

SEVEN-MARK-BOUND-CHECK.md §1. The top vector W is retained even
when the leading square has more than one inverse. A finite position
is tested by a genuine real square.
-/

@[expose] public section
namespace StructureCompetition.SevenMarks
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open StructureCompetition.SignedGluing
open scoped Polynomial
noncomputable section

structure Curve where
  axes : Axes
  base : Six
  step : Six
  W : Quad

def Curve.valid (y : Curve) := y.axes.2.2 ≠ 0 ∧ y.W.a = 1

def Curve.panel (y : Curve) : Panel := (y.axes,y.base,y.step,Q y.axes y.W)

def Curve.atRow (y : Curve) (t : ℝ) := arcRows y.panel t
def Curve.marked (y : Curve) (t : ℝ) := ∃ z, y.atRow t = Q y.axes z
def Curve.infinite (y : Curve) := ∃ d, y.step = (2:ℝ) • cross y.axes y.W d

def Curve.position (y : Curve) : Option ℝ → Prop
  | some t => y.marked t
  | none => y.infinite

def Curve.positions (y : Curve) : Set (Option ℝ) := {p | y.position p}

def Curve.row (y : Curve) (i : Fin 6) : ℝ[X] :=
  C (y.base i)+C (y.step i)*X+C (Q y.axes y.W i)*X^2

variable (y : Curve)

theorem Curve.evaluate (i : Fin 6) (t : ℝ) :
    eval t (y.row i) = y.atRow t i := by
  simp [row,atRow,arcRows,panel]
  ring

theorem Curve.leading (i : Fin 6) :
    Leading 2 (y.row i) (Q y.axes y.W i) (y.step i) := by
  refine ⟨by decide,?_,?_,?_⟩
  · unfold row;compute_degree!
  all_goals norm_num [row,coeff_C,coeff_C_mul,coeff_X,coeff_X_pow]

theorem Curve.monic {y : Curve} (h : y.valid) :
    (y.row 0).Monic ∧ (y.row 0).natDegree = 2 := by
  have hv : (y.row 0).coeff 2 = 1 := by
    rw [(y.leading 0).head,six_Q]
    simp [h.2]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one _ (y.leading 0).bound hv,
    natDegree_eq_of_le_of_coeff_ne_zero (y.leading 0).bound (hv.trans_ne one_ne_zero)⟩

def Curve.d := C (2*y.axes.2.2)⁻¹ * (y.row 1*y.row 2-C (2:ℝ)*(y.row 0*y.row 5))
def Curve.f := y.row 0*y.row 3+C y.axes.1*y.d
def Curve.g := y.row 0*y.row 4+C y.axes.2.1*y.d
def Curve.rA := y.f^2-(y.row 1)^2*y.d
def Curve.rB := y.g^2-(y.row 2)^2*y.d
def Curve.c₆ := y.row 1*y.g-y.row 2*y.f

theorem Curve.tests (t : ℝ) :
    eval t y.rA = Ra y.axes (y.atRow t) ∧ eval t y.rB = Rb y.axes (y.atRow t) ∧
      eval t y.c₆ = C₆ y.axes (y.atRow t) := by
  simp only [rA,rB,c₆,f,g,d,Ra,Rb,C₆,left,right,D,eval_mul,eval_C,eval_sub,
    eval_add,eval_pow,evaluate]
  simp [mul_assoc]

theorem Curve.test_roots {y : Curve} {t : ℝ} (h : y.valid) (ht : y.marked t) :
    IsRoot y.rA t ∧ IsRoot y.rB t ∧ IsRoot y.c₆ t := by
  obtain ⟨u,hu⟩ := ht
  obtain ⟨ha,hb,hc⟩ := y.tests t
  rw [IsRoot,IsRoot,IsRoot,ha,hb,hc,hu]
  exact square_tests h.1 u

end
end StructureCompetition.SevenMarks

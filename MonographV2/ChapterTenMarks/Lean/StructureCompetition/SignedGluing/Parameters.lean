module

public import StructureCompetition.SignedGluing.ExampleSmooth

/-!
# Interpolation at the two fixed positions

SIGNED-GLUING.md (6). The two prescribed residues are a r² and
b r². For the estimates keep a and b anywhere in the closed unit interval
with either sign. Only at the end impose the common sign.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def displacement (r a b : ℝ) := (3/8+(a+b)/2)*r
def tilt (r a b : ℝ) := 1/2-r*(b-a)/2

def instanceAt (r a b c : ℝ) : Params := (c*r^2,r,displacement r a b,1/2,tilt r a b)
def signedParams (r a b : ℝ) := instanceAt r a b a
def signedPanel (r a b : ℝ) :=
  examplePanel (a*r^2) r (displacement r a b) (1/2) (tilt r a b)

def centerPoint : Params := (0,0,0,1/2,1/2)

structure Small (r a b : ℝ) : Prop where
  pos : 0 < r
  cap : r ≤ 1/4
  left : |a| ≤ 1
  right : |b| ≤ 1

variable {r a b c : ℝ}

theorem Small.square_le (h : Small r a b) : r^2 ≤ r := by
  nlinarith only [h.pos,h.cap]

theorem Small.residue_le (h : Small r a b) (hc : |c| ≤ 1) : |c*r^2| ≤ r := by
  rw [abs_mul,abs_sq]
  exact (mul_le_of_le_one_left (sq_nonneg _) hc).trans h.square_le

theorem Small.offset (h : Small r a b) : |displacement r a b| ≤ 2*r := by
  rw [displacement,abs_mul,abs_of_pos h.pos]
  apply mul_le_mul_of_nonneg_right _ h.pos.le
  have ht := abs_le.mp h.left
  have hu := abs_le.mp h.right
  rw [abs_le]
  constructor <;> linarith

theorem Small.tilt (h : Small r a b) : |SignedGluing.tilt r a b - 1/2| ≤ r := by
  rw [SignedGluing.tilt,show 1/2-r*(b-a)/2-1/2 = -(r*((b-a)/2)) by ring,
    abs_neg,abs_mul,abs_of_pos h.pos]
  apply mul_le_of_le_one_right h.pos.le
  have ht := abs_le.mp h.left
  have hu := abs_le.mp h.right
  rw [abs_le]
  constructor <;> linarith

theorem Small.close (h : Small r a b) (hc : |c| ≤ 1) :
    dist (instanceAt r a b c) centerPoint ≤ 2*r := by
  simp only [instanceAt,centerPoint,Prod.dist_eq,max_le_iff,Real.dist_eq,sub_zero,sub_self,
    abs_zero,abs_of_pos h.pos]
  have hr := h.pos
  exact ⟨(h.residue_le hc).trans (by linarith),by linarith,h.offset,by linarith,
    h.tilt.trans (by linarith)⟩

theorem parameter_change (r a b : ℝ) :
    dist (signedParams r a b) (instanceAt r a b b) = |b-a| * r^2 := by
  simp only [signedParams,instanceAt,Prod.dist_eq,dist_self,max_eq_left dist_nonneg]
  rw [Real.dist_eq,← sub_mul,abs_mul,abs_sq,abs_sub_comm]

end
end StructureCompetition.SignedGluing

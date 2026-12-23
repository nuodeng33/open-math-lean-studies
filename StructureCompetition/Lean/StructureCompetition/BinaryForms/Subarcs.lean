module

public import StructureCompetition.BinaryForms.BoundarySlope

/-! Subdivide each cosine interval equally and pull the subdivision back to the original critical arc. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d n j : ℕ} {B : ℂ → ℂ} {x y a : ℝ} {φ : ℝ → ℝ}

def edgeTick (d n : ℕ) (a : ℝ) (j : ℕ) := a+j*step (d*n)

def parameterCut (x y : ℝ) (φ : ℝ → ℝ) (d n : ℕ) (a : ℝ) (j : ℕ) :=
  Function.invFunOn φ (Icc x y) (edgeTick d n a j)

theorem edge_start (d n : ℕ) (a : ℝ) : edgeTick d n a 0=a := by simp [edgeTick]

theorem edge_end (hd : 0<d) (hn : 0<n) (a : ℝ) : edgeTick d n a n=a+step d := by
  rw [edgeTick,step,step,Nat.cast_mul]
  field_simp

theorem edge_succ (d n : ℕ) (a : ℝ) (j : ℕ) :
    edgeTick d n a (j+1)=edgeTick d n a j+step (d*n) := by
  rw [edgeTick,edgeTick,Nat.cast_add,Nat.cast_one]
  ring

theorem edge_order (hd : 0<d) (hn : 0<n) (a : ℝ) : StrictMono (edgeTick d n a) :=
  fun _ _ he => add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr he)
    (step_positive (Nat.mul_pos hd hn))) _

theorem LiftedArc.cut (h : LiftedArc d B x y a φ) (hd : 0<d) (hn : 0<n)
    (hl : x<y) (hj : j≤n) :
    parameterCut x y φ d n a j∈Icc x y ∧
    φ (parameterCut x y φ d n a j)=edgeTick d n a j := by
  apply Function.invFunOn_pos
  apply intermediate_value_Icc hl.le h.cont.continuousOn
  rw [h.left,h.right]
  have hm := (edge_order hd hn a).monotone
  exact ⟨(edge_start d n a).symm.trans_le (hm (Nat.zero_le _)),(hm hj).trans_eq (edge_end hd hn a)⟩

theorem LiftedArc.cut_total (h : LiftedArc d B x y a φ) (hd : 0<d) (hn : 0<n)
    (hl : x<y) :
    parameterCut x y φ d n a n-parameterCut x y φ d n a 0=y-x := by
  rw [parameterCut,parameterCut,edge_start,edge_end hd hn,←h.right,←h.left]
  rw [h.monotone.injOn.leftInvOn_invFunOn (right_mem_Icc.mpr hl.le),
    h.monotone.injOn.leftInvOn_invFunOn (left_mem_Icc.mpr hl.le)]

end
end StructureCompetition.BinaryForms

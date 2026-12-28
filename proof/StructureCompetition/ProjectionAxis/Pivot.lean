module

public import StructureCompetition.Triangulation.Prism
public import Mathlib.Topology.Order.IntermediateValue

/-! Moving the staircase through one vertex, with arbitrary coincidences in the two levels. -/
@[expose] public section
namespace StructureCompetition.ProjectionAxis
open Triangulation Triangulation.Prism Intrinsic.Marked
open scoped Classical
noncomputable section

variable {V T : Type} [Fintype V] [Fintype T] {n : ℕ}

def loadAt (w : V → ℝ) (p : ℕ) := ∑ v, if label v < p then w v else 0

theorem locate_pivot (w : V → ℝ) (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ ∑ v, w v) :
    ∃ p : ℕ, loadAt w p ≤ t ∧ t ≤ loadAt w (p+1) := by
  have start : loadAt w 0 = 0 := by simp [loadAt]
  have ex : ∃ q, t ≤ loadAt w (q+1) := by
    refine ⟨Fintype.card V,?_⟩
    have h (v : V) : label v < Fintype.card V + 1 := Nat.lt_succ_of_lt (Fintype.equivFin V v).isLt
    simpa only [loadAt,h,ite_true] using hi
  refine ⟨Nat.find ex,?_,Nat.find_spec ex⟩
  cases h : Nat.find ex with
  | zero => rwa [start]
  | succ p => exact le_of_not_gt fun gt => Nat.find_min ex (show p < Nat.find ex by omega) gt.le

def share (p : ℕ) (s : ℝ) (v : V) := if label v < p then 1 else if p < label v then 0 else s

theorem share_unit {p : ℕ} {v : V} {s : ℝ} (h : s ∈ Set.Icc (0:ℝ) 1) :
    share p s v ∈ Set.Icc (0:ℝ) 1 := by
  unfold share
  split
  · exact ⟨zero_le_one,le_rfl⟩
  split
  · exact ⟨le_rfl,zero_le_one⟩
  exact h

theorem share_height (w : V → ℝ) (p : ℕ) (s : ℝ) :
    (∑ v, share p s v * w v) = (1-s)*loadAt w p + s*loadAt w (p+1) := by
  rw [loadAt,loadAt,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rcases lt_trichotomy (label v) p with h|h|h
  · simp [share,h,show label v < p+1 by omega]
    ring
  · simp [share,h]
  simp [share,h,h.not_gt,show ¬label v < p+1 by omega]

theorem weighted_pivot (x a b : V → ℝ) (t : ℝ)
    (lo : (∑ v, x v*a v) ≤ t) (hi : t ≤ ∑ v, x v*b v) :
    ∃ (p : ℕ) (s : ℝ), s ∈ Set.Icc (0:ℝ) 1 ∧
      ∑ v, ((1-share p s v)*x v*a v + share p s v*x v*b v) = t := by
  let w := fun v => x v*b v - x v*a v
  let y := t - ∑ v, x v*a v
  have upper : y ≤ ∑ v, w v := by
    unfold y w
    rw [Finset.sum_sub_distrib]
    linarith only [hi]
  obtain ⟨p,hp,hq⟩ := locate_pivot w y (sub_nonneg.mpr lo) upper
  let f := fun s : ℝ => (1-s)*loadAt w p + s*loadAt w (p+1)
  have cont : Continuous f := by unfold f;fun_prop
  obtain ⟨s,hs,eq⟩ := intermediate_value_Icc zero_le_one cont.continuousOn
    (show y ∈ Set.Icc (f 0) (f 1) by simpa [f] using And.intro hp hq)
  refine ⟨p,s,hs,?_⟩
  have sum : ∑ v, share p s v * w v = y := (share_height w p s).trans eq
  calc
    _ = ∑ v, (share p s v*w v + x v*a v) := by
      apply Finset.sum_congr rfl
      intro v _
      unfold w
      ring
    _ = t := by rw [Finset.sum_add_distrib,sum];exact sub_add_cancel _ _

end
end StructureCompetition.ProjectionAxis

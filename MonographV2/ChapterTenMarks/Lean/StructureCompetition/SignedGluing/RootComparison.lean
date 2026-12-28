module

public import StructureCompetition.SignedGluing.RootControl

/-!
# Local uniqueness and motion at a prescribed position

SIGNED-GLUING.md §3. Compare an actual root first to the target
position, then compare both scalar factors of the square invariant.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

variable {z y w : Panel} {a K r s t : ℝ}

theorem RootControl.unique (h : RootControl z a K r) (hw : dist w z < r)
    (hs : dist s a < r) (ht : dist t a < r) (ha : HasSquare w s) (hb : HasSquare w t) :
    s=t := by
  have hx := slope_identity w s t
  rw [show primaryAt w s = 0 from ha.passes.1,show primaryAt w t = 0 from hb.passes.1,
    sub_zero] at hx
  have hn := abs_pos.mp (zero_lt_one.trans (h.slope _ hw _ _ hs ht))
  exact sub_eq_zero.mp ((mul_eq_zero.mp hx.symm).resolve_right hn)

theorem RootControl.position (h : RootControl z a K r) (hw : dist w z < r)
    (hy : dist y z < r) (ht : dist t a < r) (ha : HasSquare w t)
    (hb : primaryAt y a = 0) : dist t a ≤ K*dist w y := by
  have hr : dist a a < r := by rw [dist_self];exact h.positive
  have hl := h.lipschitz _ hw _ hy a a hr hr
  rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg] at hl
  have h₁ : dist (primaryAt w a) (primaryAt y a) ≤ K*dist w y := (max_le_iff.mp hl).1
  rw [hb,dist_zero_right,Real.norm_eq_abs] at h₁
  have h₂ := slope_identity w t a
  rw [show primaryAt w t = 0 from ha.passes.1,zero_sub] at h₂
  rw [Real.dist_eq]
  apply (le_mul_of_one_le_right (abs_nonneg (t-a)) (h.slope _ hw _ _ ht hr).le).trans
  rwa [← abs_mul,← h₂,abs_neg]

theorem RootControl.compare (h : RootControl z a K r) (hw : dist w z < r)
    (hy : dist y z < r) (ht : dist t a < r) (ha : HasSquare w t)
    (hb : primaryAt y a = 0) : dist (value w t) (value y a) ≤ K^2*dist w y := by
  have hr : dist a a < r := by rw [dist_self];exact h.positive
  have hl := h.lipschitz _ hw _ hy t a ht hr
  rw [Prod.dist_eq] at hl
  apply (max_le_iff.mp hl).2.trans
  rw [pow_two,mul_assoc]
  exact mul_le_mul_of_nonneg_left (max_le (le_mul_of_one_le_left dist_nonneg h.one)
    (h.position hw hy ht ha hb)) (zero_le_one.trans h.one)

end
end StructureCompetition.SignedGluing

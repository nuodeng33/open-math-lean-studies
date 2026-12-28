module

public import StructureCompetition.SignedGluing.Localization

/-!
# Lipschitz estimates and a nonzero divided difference near a root

SIGNED-GLUING.md §3. The two scalar factors of the invariant are
controlled separately. They remain regular at the limiting square
entries even though the actual input coordinates can diverge.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def rootMap (p : Panel × ℝ) := (primaryAt p.1 p.2,value p.1 p.2)

structure RootControl (z : Panel) (a K r : ℝ) : Prop where
  one : 1 ≤ K
  positive : 0 < r
  slope : ∀ w, dist w z < r → ∀ t u, dist t a < r → dist u a < r →
    1 < |slopeAt w t u|
  den : ∀ w, dist w z < r → ∀ t, dist t a < r → denominator (arcRows w t) ≠ 0
  lipschitz : ∀ w, dist w z < r → ∀ y, dist y z < r → ∀ t u, dist t a < r → dist u a < r →
    dist (rootMap (w,t)) (rootMap (y,u)) ≤ K * max (dist w y) (dist t u)

variable {z : Panel} {a : ℝ}

theorem continuous_denominator : Continuous (fun p : Panel × ℝ => denominator (arcRows p.1 p.2)) := by
  unfold denominator arcRows
  fun_prop

theorem SimpleAt.smooth (h : SimpleAt z a) : ContDiffAt ℝ 1 rootMap (z,a) := by
  apply primary_smooth.contDiffAt.prodMk
  have hd := h.2
  unfold denominator arcRows at hd
  simp only [value,factors,residual,ratio,denominator,arcRows]
  fun_prop (disch := exact hd)

theorem SimpleAt.control (h : SimpleAt z a) :
    ∃ K r, RootControl z a K r := by
  obtain ⟨L,V,hV,hL⟩ := h.smooth.exists_lipschitzOnWith
  have hs := continuous_slope.abs.continuousAt (x:=(z,a,a))
  have hd := continuous_denominator.continuousAt (x:=(z,a))
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (hs.eventually (lt_mem_nhds h.1))
  obtain ⟨s,ht,hc⟩ := Metric.mem_nhds_iff.mp (inter_mem hV (hd.eventually_ne h.2))
  have hm (w : Panel) (hw : dist w z < min r s) (t : ℝ) (hu : dist t a < min r s) :
      (w,t) ∈ V ∧ denominator (arcRows w t) ≠ 0 := by
    apply hc (a:=(w,t))
    rw [Metric.mem_ball,Prod.dist_eq]
    exact max_lt (lt_min_iff.mp hw).2 (lt_min_iff.mp hu).2
  refine ⟨max 1 L,min r s,le_max_left ..,lt_min hr ht,?_,
    fun w hw t hu => (hm w hw t hu).2,?_⟩
  · intro w hw t u hv hu
    apply hb (a:=(w,t,u))
    rw [Metric.mem_ball,Prod.dist_eq,Prod.dist_eq]
    exact max_lt (lt_min_iff.mp hw).1 (max_lt (lt_min_iff.mp hv).1 (lt_min_iff.mp hu).1)
  intro w hw y hy t u hv hu
  exact (hL.dist_le_mul (w,t) (hm w hw t hv).1 (y,u) (hm y hy u hu).1).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) dist_nonneg)

end
end StructureCompetition.SignedGluing

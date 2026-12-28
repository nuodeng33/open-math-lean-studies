module

public import StructureCompetition.SignedGluing.RootComparison

/-!
# One actual position near each of the two roots

SIGNED-GLUING.md §3. Existence of two independent products now
forces both sides of the limiting pencil to be seen. The two actual
positions can move, and either order is allowed.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def BothSides (r s : ℝ) (w : Panel) :=
  ∃ t u : ℝ, HasSquare w t ∧ HasSquare w u ∧ dist t (-1) < r ∧ dist u 1 < s

variable {z : Panel} {K L r s : ℝ}

theorem TwoRoots.sides (h : TwoRoots z) (hl : RootControl z (-1) K r)
    (hr : RootControl z 1 L s) : ∀ᶠ w in 𝓝 z, TwoOrLow w → BothSides r s w := by
  obtain ⟨R,hR⟩ := exclude_infinity h.last
  have ht := h.tube (lt_min hl.positive hr.positive) R
  filter_upwards [hR,ht,Metric.ball_mem_nhds z hl.positive,Metric.ball_mem_nhds z hr.positive]
    with w hw he ha hb
  intro hh
  obtain ⟨⟨t,u,hn,h₁,h₂⟩,hc⟩ := hw hh
  have loc (v : ℝ) (hv : HasSquare w v) : dist v (-1) < r ∨ dist v 1 < s :=
    (he v (hc v hv) hv).imp (fun g => (lt_min_iff.mp g).1) (fun g => (lt_min_iff.mp g).2)
  rcases loc _ h₁ with ht'|ht' <;> rcases loc _ h₂ with hu'|hu'
  · exact (hn (hl.unique ha ht' hu' h₁ h₂)).elim
  · exact ⟨t,u,h₁,h₂,ht',hu'⟩
  · exact ⟨u,t,h₂,h₁,hu',ht'⟩
  exact (hn (hr.unique hb ht' hu' h₁ h₂)).elim

def Matched (z : Panel) (e : ℝ) :=
  ∃ p q : ℝ × ℝ, invariant p = invariant q ∧
    dist p (value z (-1)) ≤ e ∧ dist q (value z 1) ≤ e

theorem TwoRoots.stability (h : TwoRoots z) :
    ∃ K > (0:ℝ), ∃ V ∈ 𝓝 z, ∀ w ∈ V, TwoOrLow w → ∀ y ∈ V,
      primaryAt y (-1) = 0 → primaryAt y 1 = 0 → Matched y (K*dist w y) := by
  obtain ⟨A,r,hl⟩ := h.left.control
  obtain ⟨B,s,hr⟩ := h.right.control
  have hc : Continuous (fun p : Panel => p.1.2.2) := by fun_prop
  have he := hc.continuousAt.eventually_ne h.nonzero
  have hm : ∀ᶠ w in 𝓝 z, dist w z < r ∧ dist w z < s :=
    inter_mem (Metric.ball_mem_nhds z hl.positive) (Metric.ball_mem_nhds z hr.positive)
  have ht := (h.sides hl hr).and (he.and hm)
  have hp := zero_lt_one.trans_le hl.one
  refine ⟨max (A^2) (B^2),lt_max_of_lt_left (by positivity),_,ht,?_⟩
  rintro w ⟨hw,h₀,h₁,h₂⟩ hm y ⟨_,_,hy₁,hy₂⟩ hp₁ hp₂
  obtain ⟨t,u,h₃,h₄,ht',hu⟩ := hw hm
  refine ⟨_,_,invariant_same h₃ h₄ h₀ (hl.den _ h₁ _ ht') (hr.den _ h₂ _ hu),?_,?_⟩
  · exact (hl.compare h₁ hy₁ ht' h₃ hp₁).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) dist_nonneg)
  exact (hr.compare h₂ hy₂ hu h₄ hp₂).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) dist_nonneg)

end
end StructureCompetition.SignedGluing

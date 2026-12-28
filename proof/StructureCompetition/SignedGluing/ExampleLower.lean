module

public import StructureCompetition.SignedGluing.Mismatch

/-!
# Uniform lower bound against every six-gate readout pair

SIGNED-GLUING.md §3. The separation parameter |b−a| can be
arbitrarily small compared to r. The neighborhood is independent of
both endpoint parameters and of the competitor.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def jointError (x : Params) := rho24 (highAt x) (lowAt x)

theorem close_center {R : ℝ} (hR : 0 < R) :
    ∃ δ > (0:ℝ), ∀ r a b : ℝ, Small r a b → r < δ →
      dist (examplePair (signedParams r a b)) (examplePair centerPoint) < R/2 ∧ |b-a| * r < R/2 := by
  obtain ⟨ε,he,hε⟩ := Metric.continuousAt_iff.mp
    (example_continuous.continuousAt (x:=centerPoint)) (R/2) (by positivity)
  refine ⟨min (ε/2) (R/4),by positivity,?_⟩
  intro r a b h hr
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hr
  have ht := (abs_sub _ _).trans (add_le_add h.right h.left)
  exact ⟨hε ((h.close h.left).trans_lt (by linarith only [h₁])),
    by linarith only [mul_le_mul_of_nonneg_right ht h.pos.le,h₂]⟩

theorem joint_lower :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ δ > (0:ℝ), ∀ r a b : ℝ, Small r a b → r < δ →
      |b-a| * r ≤ K * jointError (signedParams r a b) := by
  obtain ⟨K,_,R,hR,hd⟩ := reference_detects (l:=1/2) (m:=1/2) (by norm_num) (by norm_num)
  obtain ⟨δ,hδ,he⟩ := close_center hR
  let A := max 1 (26*K)
  have ha : 1 ≤ A := le_max_left _ _
  have hp := zero_lt_one.trans_le ha
  refine ⟨A,ha,δ,hδ,?_⟩
  intro r a b h hr
  obtain ⟨hx,hs⟩ := he r a b h hr
  rw [mul_comm A,← div_le_iff₀ hp]
  apply (Metric.le_infDist joint_nonempty).mpr
  intro y hy
  rw [div_le_iff₀ hp]
  change |b-a| * r ≤ dist (examplePair (signedParams r a b)) y * A
  by_cases hv : y ∈ Metric.ball (examplePair centerPoint) R
  · have hq : (examplePrefix (a*r^2)).h ≠ 0 := box_nonzero (h.in_box h.left)
    have h₁ := example_weak hq r (displacement r a b) (1/2) (tilt r a b)
    have h₂ := example_positions (a*r^2) r (displacement r a b) (tilt r a b)
    have hm := hd y hv hy _ _ _ (upperData r (displacement r a b))
      (lowerData r (1/2) (tilt r a b))
      (show examplePair (signedParams r a b) ∈ Metric.ball (examplePair centerPoint) R from
        hx.trans (by linarith only [hR])) h₁ hq rfl rfl h₂.1 h₂.2
    have hu : |b-a| * r ≤ 26*(K*dist y (examplePair (signedParams r a b))) := h.mismatch hm
    rw [dist_comm y,← mul_assoc,mul_comm (26*K)] at hu
    exact hu.trans (mul_le_mul_of_nonneg_left (le_max_right ..) dist_nonneg)
  rw [Metric.mem_ball,not_lt] at hv
  have hg := dist_triangle y (examplePair (signedParams r a b)) (examplePair centerPoint)
  rw [dist_comm y (examplePair (signedParams r a b))] at hg
  exact (show |b-a| * r ≤ dist (examplePair (signedParams r a b)) y by
    linarith only [hs,hx,hv,hg]).trans (le_mul_of_one_le_right dist_nonneg ha)

end
end StructureCompetition.SignedGluing

module
public import Ch6Upper.Plane56AxisDecode
public import Ch6Upper.Plane56AxisRatio
public import Ch6Upper.Plane56ScaleEstimate
public import Ch6Upper.Plane56JointValue

@[expose] public section

/-! Compare the maximum reduced error to the worst full sphere error.
The only auxiliary premise is the specified centered axis box. -/
namespace Ch6Upper.Plane56.Axis
open MF25.ChapterSix.UpperComplete Ch6Upper.Plane56.ThinError MultiplicationBudget.DropUnion
open MF25.ChapterSix.HistoryJets MF25.ChapterSix.Quartic Metric
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 23000

theorem pointwise_lower (S : AxisSeed) {x : BoundarySpace} (hx : ‖x‖ = 1)
    (hp : 0 < infDist x (completed full56)) :
    pullbackCost⁻¹ * (infDist x (completed full56))^(53/2:ℝ) ≤ jointValue := by
  have hu := leading_bound S x
  have h := abs_pos.mp (lt_of_lt_of_le hp hu)
  have h55 := next_bound S hx hp
  have hs := compress_pos h
  have hl := compress_le (unit_coeff hx 56)
  have ha : |offset x (compress x)| ≤ 1 :=
    (offset_small (unit_coeff hx) h h55).trans (by norm_num [small])
  let p := straight x (compress x)
  have hb : projectBase p ∈ unitBox56 := inside (unit_coeff hx) h h55
  have hr : infDist (project p) jointBoundary56 ≤ jointValue :=
    joint_bounds _ hb (p.coeff 4)
  apply power_cost hp hu
  exact (reduced_to_full h hs hl ha).trans
    (mul_le_mul_of_nonneg_left hr (mul_nonneg (by norm_num) (loss_pos h hs).le))

theorem lower_estimate (S : AxisSeed) :
    pullbackCost⁻¹ * allError^(53/2:ℝ) ≤ jointValue := by
  rcases eight_range.1.eq_or_lt with hz|hp
  · rw [←hz,Real.zero_rpow (by norm_num : (53/2:ℝ) ≠ 0),mul_zero]
    exact joint_nonneg
  obtain ⟨x,hx,he,_⟩ := peak_attained (completed full56)
  change infDist x (completed full56) = allError at he
  rw [←he] at hp ⊢
  exact pointwise_lower S hx hp

#print axioms pointwise_lower
#print axioms lower_estimate
end
end Ch6Upper.Plane56.Axis

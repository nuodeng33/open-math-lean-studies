import SecondFiniteLostInputRows

namespace MultiplicationBudget.BReflection.Semilinear
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.QuarterRank
noncomputable section
variable {E:Type} [Field E] [Algebra ℚ E]
set_option maxHeartbeats 900000

/-- The original high h1 and H specialize to zero when the lost first
direction's normalized a is zero, for both one- and neither-retained
labels. This consumes original, already checked, zero-pivot ideal edges. -/
theorem secondFiniteLostPureHigh_one (z:ℕ→E) (ha:z 0=0):
    evalR 41 (secondChartMask false true z) biProjectedRow1=0 ∧
      evalR 41 (secondChartMask false true z) biProjectedRow2=0:=by
  rw [chartLost5Input1,chartLost5Input2]
  have hd:=secondChartDivisorCheck_sound 41 0 (by decide) z chartPacked031Value12 chartPacked031Value13 (by decide +kernel)
  rw [ha,show evalR 41 z chartPacked031Value12=0 from rfl,sub_zero] at hd
  let e:=chartPacked031Edges.get ⟨12,by decide⟩
  have H:=chartPacked031_sound e (List.get_mem _ _) z
  change evalR 41 z chartPacked031Value203-evalR 41 z chartPacked031Value12=evalR 41 z chartPacked031Value13*evalR 41 z chartPacked031Value16 at H
  rw [hd,zero_mul,show evalR 41 z chartPacked031Value12=0 from rfl,sub_zero] at H
  have H2:=chart22Edge4_sound z
  have he:chart22Val13=chartPacked031Value13:=by decide +kernel
  rw [he,hd,zero_mul,show evalR 41 z chart22Val12=0 from rfl,sub_zero] at H2
  exact ⟨H,H2⟩

theorem secondFiniteLostPureHigh_neither (z:ℕ→E) (ha:z 0=0):
    evalR 41 (secondChartMask false false z) biProjectedRow1=0 ∧
      evalR 41 (secondChartMask false false z) biProjectedRow2=0:=by
  rw [chartLost9Input1,chartLost9Input2]
  have hd:=secondChartDivisorCheck_sound 41 0 (by decide) z chart22Val12 chart22Val13 (by decide +kernel)
  rw [ha,show evalR 41 z chart22Val12=0 from rfl,sub_zero] at hd
  have H:=chart22Edge5_sound z
  have H2:=chart22Edge4_sound z
  rw [hd,zero_mul,show evalR 41 z chart22Val12=0 from rfl,sub_zero] at H H2
  exact ⟨H,H2⟩

#print axioms secondFiniteLostPureHigh_one
#print axioms secondFiniteLostPureHigh_neither
end
end MultiplicationBudget.BReflection.Semilinear

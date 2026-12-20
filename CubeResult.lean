module
public import GridMeasure
public import GridReplay
@[expose] public section

/-! Supplemental numerical endpoint quoted in §4. This is mass of the
initialization union, not the probability of a positive probe. -/
open MeasureTheory
open scoped NNReal ENNReal
noncomputable section
namespace MAIS.CoinLine.Mixed.Geometry

theorem extra_bound {v : ℝ≥0} (hv : v ≠ 0) :
    AngleCert.gridFloor ≤ (rowLaw v).real (supplement \ baseline 4) := by
  obtain ⟨S,_,h,hS⟩ := Grid.packet_budget hv Grid.grid_budget
  have hm : S ⊆ supplement \ baseline 4 := fun q hq => (hS q hq).1
  exact le_trans (by simpa only [AngleCert.gridFloor,Nat.cast_ofNat] using h)
    (measureReal_mono hm)

theorem row_bound_four {v : ℝ≥0} (hv : v ≠ 0) :
    (441357:ℝ)/1000000 ≤ (rowLaw v).real classified :=
  le_trans (by norm_num [AngleCert.gridFloor]) (classified_row hv Grid.grid_budget)

theorem width_two_lower {v : ℝ≥0} (hv : v ≠ 0) :
    (194796:ℝ)/1000000 ≤ (initial 2 v).real (classifiedEvent 2) :=
  classified_lower hv Grid.grid_budget

#print axioms extra_bound
#print axioms row_bound_four
#print axioms width_two_lower
end MAIS.CoinLine.Mixed.Geometry

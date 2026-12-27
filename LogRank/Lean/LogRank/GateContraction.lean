module

public import LogRank.GateSign

/-! Verify the vertices of the signed orthants and interpolate one
coordinate at a time. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FourTree

open Finset Grid Signal LogRank.Positive
variable {n t m q N k : ℕ}

set_option maxHeartbeats 1200000 in
theorem corners {a b c d : ℝ} (ha : corner a) (hb : corner b) (hc : corner c)
    (hd : corner d) : Legal a b c d := by
  rcases ha with rfl|rfl|rfl <;>
    rcases hb with rfl|rfl|rfl <;>
    rcases hc with rfl|rfl|rfl <;>
    rcases hd with rfl|rfl|rfl <;>
    norm_num [Legal,mix]

theorem contraction {a b c d : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hc : |c| ≤ 1) (hd : |d| ≤ 1) :
    3*|mix a b c d| ≤ |a|+|b|+|c|+|d| := by
  apply extend_one ha
  intro u hu
  apply (rotate _ _ _ _).mpr
  apply extend_one hb
  intro v hv
  apply (rotate _ _ _ _).mpr
  apply extend_one hc
  intro w hw
  apply (rotate _ _ _ _).mpr
  apply extend_one hd
  intro z hz
  exact corners hz (corner_neg hu) (corner_neg hv) (corner_neg hw)

end LogRank.FourTree

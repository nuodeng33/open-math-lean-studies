module

public import LogRank.CorrectionRate

/-! Sublinear dependence on both the correction rank and the
quadratic defect. All integers are calculated on the original
table before any restriction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.CorrectionPower

open BinaryGrowth Weighted OrthogonalBound LogRankConjecture Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
    {f : X → Y → Bool} {g : X → X → Bool}

theorem result (f : X → Y → Bool) (L : Matrix X Y ℝ) :
    detCommComplexity f ≤ budget (bitMatrix f).rank L.rank (defect (bitMatrix f-L)) := by
  let r := (bitMatrix f).rank
  let d := defect (bitMatrix f-L)
  let l := height (1+r+L.rank)
  let b := knob L.rank d l
  let j := height (4*b*l)
  obtain ⟨hm,hd⟩ := knob_price (m := L.rank) (d := d) (l := l) (height_pos _)
  exact ((rectangular f L (knob_pos _ _ _) (lt_two_height _).le hm hd
    (lt_two_height _).le (tuning r j)).cost_le.trans (cost_budget r L.rank d))

theorem spectral [DecidableEq X] (h : (bitMatrix g).IsHermitian) :
    detCommComplexity g ≤ budget (bitMatrix g).rank (minority h) 0 := by
  let r := (bitMatrix g).rank
  let l := height (1+r+minority h)
  let b := knob (minority h) 0 l
  let j := height (4*b*l)
  have hm := (knob_price (m := minority h) (d := 0) (l := l) (height_pos _)).1
  exact ((inertia h (knob_pos _ _ _) (lt_two_height _).le hm
    (lt_two_height _).le (tuning r j)).cost_le.trans (cost_budget r (minority h) 0))

end LogRank.CorrectionPower

import SevenActualSuccessMass
open Set MeasureTheory
open scoped BigOperators ENNReal
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 2500000

/-- The original arithmetic cell discards the entire event when the two
extra coefficient tests fail. When it accepts, the probability is the
literal translated-prefix event. No successful extra test is assumed. -/
def actualCellMass (n k:ℕ) (c γ Δ:ℝ) (a:Option ℕ) : ℝ :=
  if extra n k then actualSuccessMass n k c γ Δ a else 0

theorem cell_actualMass (n m k:ℕ) (c γ Δ q t κ:ℝ)
    (hq0:0≤q) (hc:|c|≤q/22) (hq:q≤(m:ℝ)/24)
    (hγ:|γ|=t^2) (hΔ:|Δ|=t*κ)
    (ht0:0≤t) (ht:t≤(A:ℝ)*n/B)
    (hk0:0≤κ) (hk:κ≤((k:ℝ)+1)/2880) :
    belowPair (cell n m k)
      (actualCellMass n k c γ Δ none,
       ∑ a∈Finset.range 36, ((44-(slots.map (rowData n m))[a]!.1:ℕ):ℝ)
         *actualCellMass n k c γ Δ (some a)) := by
  unfold cell actualCellMass
  by_cases he : extra n k=true
  · simp only [he,ite_true]
    apply cellRaw_actualSuccessMass n m k c γ Δ (q/22) t κ hc hγ hΔ (by positivity) _ ht0 ht hk0 hk
    unfold qd
    linarith only [hq]
  · have he' : extra n k=false := Bool.eq_false_of_not_eq_true he
    simp only [he',Bool.false_eq_true,ite_false,mul_zero,Finset.sum_const_zero]
    constructor <;> simp [scaleNat]

#print axioms cell_actualMass
end
end ChapterSixVolume

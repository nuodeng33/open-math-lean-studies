import SevenActualQBin
open Set MeasureTheory
open scoped BigOperators Interval ENNReal
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 2500000

def sevenQGrid (m:ℕ) : ℝ := (m:ℝ)/24

theorem sevenQGrid_mono (m:ℕ) : sevenQGrid m≤sevenQGrid (m+1) := by
  unfold sevenQGrid
  push_cast
  linarith

/-- Actual q-averaged weighted success, including the atom at q=1 from
anchor42. This is the numerator of the original weighted mixture; it is
not an independent probability assumption. -/
def actualQMixture (n k:ℕ) (σ γ Δ:ℝ) : ℝ :=
  (∫ q in (0:ℝ)..1, actualQWeighted n k (σ*q/22) γ Δ) +
    2*actualCellMass n k (σ/22) γ Δ none

theorem actualQMixture_lower (n k:ℕ) (σ γ Δ t κ:ℝ)
    (hσ:|σ|=1) (hγ:|γ|=t^2) (hΔ:|Δ|=t*κ)
    (ht0:0≤t) (ht:t≤(A:ℝ)*n/B)
    (hk0:0≤κ) (hk:κ≤((k:ℝ)+1)/2880) :
    (∑ m∈Finset.range 24, scaleNat U (cell n (m+1) k).2)/24 +
       2*scaleNat U (cell n 24 k).1 ≤ actualQMixture n k σ γ Δ := by
  unfold actualQMixture
  apply add_le_add _ (actualQAnchor42_lower n k σ γ Δ t κ hσ hγ hΔ ht0 ht hk0 hk)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a:=sevenQGrid) (n:=24)
    (f:=fun q=>actualQWeighted n k (σ*q/22) γ Δ) (μ:=volume)
    (fun m _=>actualQWeighted_integrable n k σ γ Δ _ _ (sevenQGrid_mono m))
  have hz:sevenQGrid 0=0 := by norm_num [sevenQGrid]
  have h24:sevenQGrid 24=1 := by norm_num [sevenQGrid]
  rw [hz,h24] at hsum
  rw [←hsum,Finset.sum_div]
  apply Finset.sum_le_sum
  intro m _
  have h := actualQBin_lower n (m+1) k σ γ Δ t κ (by omega) hσ hγ hΔ ht0 ht hk0 hk
  have he : (((m+1:ℕ):ℝ)-1)/24=sevenQGrid m := by unfold sevenQGrid; push_cast; ring
  rw [he] at h
  exact h

#print axioms actualQMixture_lower
end
end ChapterSixVolume

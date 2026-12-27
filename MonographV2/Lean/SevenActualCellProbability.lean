import SevenPrefixCoordinates
import SevenMixedPrefixLaw
open Set MeasureTheory
open scoped ENNReal BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 2500000

def sevenSlotAt (i:ℕ) : ℕ := if h:i<slots.length then slots[i] else 0

def actualPrefixShift (c γ Δ:ℝ) (i:ℕ) (x:DescPrefix i) : ℝ :=
  if h:i<slots.length then sevenActualShift (descY i x) c γ Δ slots[i] else 0

def roundedPrefixRadius (n k i:ℕ) : ℝ := scaleNat U (rad n k (sevenSlotAt i))
def roundedPrefixShift (n m k i:ℕ) : ℝ :=
  scaleNat U (shift0 n m (sevenSlotAt i)+(k+1)*shift1 n m (sevenSlotAt i))

theorem actualPrefixShift_measurable (c γ Δ:ℝ) (i:ℕ) : Measurable (actualPrefixShift c γ Δ i) := by
  unfold actualPrefixShift
  split
  · rename_i hi
    unfold sevenActualShift sevenTranslatedShift
    apply Measurable.add (Measurable.sub _ measurable_const) measurable_const
    change Measurable (fun x : DescPrefix i => ∑ l∈sevenHigherRows (D slots[i]) (slots[i]/2),
      descY i x (2*l+slots[i]%2)*(Nat.choose l (slots[i]/2):ℝ)*(-c)^(l-slots[i]/2))
    apply Finset.measurable_sum
    intro l _
    exact ((descY_measurable i (2*l+slots[i]%2)).mul_const _).mul_const _
  · exact measurable_const

/-- The original rounded cell recurrence now controls the conditional
probability of its actual, physically translated row tests. Previous
coordinates are the real cube coordinates and the actual anchor is a
fair sign; out-of-range dummy rows are irrelevant to the first 36. -/
theorem actualCell_prefix_lower (n m k:ℕ) (c γ Δ b t κ:ℝ) (anchor:Option ℕ)
    (hc:|c|≤b) (hγ:|γ|=t^2) (hΔ:|Δ|=t*κ)
    (hb0:0≤b) (hb:b≤(m:ℝ)/qd) (ht0:0≤t) (ht:t≤(A:ℝ)*n/B)
    (hk0:0≤κ) (hk:κ≤((k:ℝ)+1)/2880) :
    descProduct (descMixedFactor anchor (roundedPrefixRadius n k) (roundedPrefixShift n m k)) 36 ≤
      descPrefixLaw (descMixedLaw anchor) 36
        (descPrefixGood (actualPrefixShift c γ Δ) (roundedPrefixRadius n k) 36) := by
  apply descMixed_lower
  · exact actualPrefixShift_measurable c γ Δ
  · intro i; exact scaleNat_nonneg _ _
  · intro i x hx
    unfold actualPrefixShift
    split
    · rename_i hi
      have hj : slots[i]∈slots := List.getElem_mem _
      have h := sevenActualShift_bound (descY i x) c γ Δ b t κ slots[i] hj
        (fun l _ => descY_cube i x hx l) hc hγ hΔ
      have h' := realShiftBound_upper n m k slots[i] b t κ hb0 hb ht0 ht hk0 hk
      exact h.trans (by simpa only [roundedPrefixShift,sevenSlotAt,dite_eq_left hi] using h')
    · rw [abs_zero]; exact scaleNat_nonneg _ _

#print axioms actualPrefixShift_measurable
#print axioms actualCell_prefix_lower
end
end ChapterSixVolume

import KSFinalPlIncrement

namespace KSFinal
namespace PoleGrowth

open KSFinal.OneDet KSFinal.RamifiedJet PowerSeries
variable {K : Type*} [Field K] [Algebra ℚ K]
variable {D : Derivation ℚ K K} {x : K⟦X⟧} {s g : ℕ}

theorem first_fail (h : first_gap D x s g) (n : ℕ) {r : ℕ}
    (hr : r < s + min n g) : ¬ all_zero D x n r := by
  rw [price_iff]
  have h1 := monotone D x (show r+1 ≤ s + min n g from hr)
  rw [first_interval h _ (min_le_right n g)] at h1
  exact not_le.mpr (h1.trans_lt (by rw [ENat.natCast_lt_natCast]; omega))

theorem attain (h : first_gap D x s g) (n : ℕ) (hn : n ≤ g) :
    all_zero D x n (s+n) := by
  rw [price_iff]
  have hv := beyond h (s+n) (by omega)
  rw [first_interval h n hn] at hv
  simpa using hv

theorem growth (h : first_gap D x s g) (n : ℕ) (hn : n ≤ g) :
    least (all_zero D x n) (s+n) := by
  refine ⟨attain h n hn, fun r hr => first_fail h n ?_⟩
  rwa [min_eq_left hn]

theorem determinant_growth (h : first_gap D x s g) (n : ℕ) (hn : n ≤ g) :
    least (fun r => leading (jet K n ∘ taylor D x) (r+1) = 0) (s+n) := by
  have hg := growth h n hn
  exact ⟨(jet_equivalence D x _ _).mpr hg.1, fun i hi =>
    (jet_equivalence D x _ _).not.mpr (hg.2 i hi)⟩

/-- No compatibility or common choice of data across depths is used. -/
theorem reselect (D : Derivation ℚ K K) {ι : ℕ → Type*}
    (inputs : ∀ n, ι n → K⟦X⟧) (n : ℕ) (hn : n ≤ g) (hi : Nonempty (ι n))
    (hc : ∀ i, first_gap D (inputs n i) s g) :
    least (fun r => ∃ i, all_zero D (inputs n i) n r) (s+n) := by
  obtain ⟨i⟩ := hi
  refine ⟨⟨i, attain (hc i) n hn⟩, ?_⟩
  rintro j hj ⟨l,hl⟩
  exact (growth (hc l) n hn).2 j hj hl

end PoleGrowth
end KSFinal

import KSFinalRePeak

namespace KSFinal
noncomputable section
namespace RamifiedEight
open SpectralMenu StructureCompetition SupportChoice RamifiedJet
open scoped Classical

variable {K : Type} [Field K] {E H c j e i : ℕ}

theorem plan1 : Plan 840 ![840] := by unfold Plan; decide +kernel
theorem plan2 : Plan 35 ![35,24] := by unfold Plan; decide +kernel
theorem plan3 : Plan 24 ![5,7,24] := by unfold Plan; decide +kernel
theorem plan4 : Plan 8 ![5,6,7,8] := by unfold Plan; decide +kernel

theorem peak_upper (hH : 0 < H) (hj : 0 < j) (h : peak j * H ≤ c) :
    Slots 8 H j c := by
  by_cases h1 : j = 1
  · subst j; exact from_plan plan1 h
  by_cases h2 : j = 2
  · subst j; exact from_plan plan2 h
  by_cases h3 : j = 3
  · subst j; exact from_plan plan3 h
  rw [peak,ite_eq_right h1,ite_eq_right h2,ite_eq_right h3] at h
  exact slots_mono (by omega : 4 ≤ j) (from_plan plan4 h) (by decide) hH (by decide)

theorem peak_exact (hH : 0 < H) (hj : 0 < j) :
    Fits 8 H (fun _ : Fin j => c) ↔ peak j * H ≤ c :=
  ⟨fun h => peak_lower (fit_slots h),fun h => slots_fit (peak_upper hH hj h)⟩

theorem covers_peak (K : Type) [Field K] (hH : 0 < H) (hj : 0 < j) :
    Covers (ok K 8 H c) j ↔ peak j * H ≤ c :=
  (coverage K (by decide) hH hj).trans (peak_exact hH hj)

theorem worst_peak (K : Type) [Field K] (hH : 0 < H) (hj : 0 < j) :
    Works K 8 H (fun _ : Fin j => c) ↔ peak j * H ≤ c :=
  (all_inputs K (by decide) hH hj).symm.trans (covers_peak K hH hj)

end RamifiedEight
end
end KSFinal

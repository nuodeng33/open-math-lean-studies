import KSFinalSRealize

namespace KSFinal
noncomputable section
namespace Signal
open Forms


open KSFull KSFinal.Actual KSFinal.Quartic KSFinal.Budget
variable {d : ℚ}
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)


variable (hd : d≠0) (B : TraceFrame (system hd).Z (tr ℚ KSFull.C) 4)

theorem coordinate_count : Module.finrank ℚ Encoding=64 := by
  rw [Module.finrank_matrix,eight,Module.finrank_self]

def wins (d : ℚ) (M : Actual.O) := better (general d {M}) (wanted d)

theorem read_criterion (M : Actual.O) (hM : M∈equivariant (system hd) 0) :
    wins d M ↔ encode hd B M≠0 := by
  have hh : ∀ U∈({M} : Set Actual.O), U∈equivariant (system hd) 0 := by simpa
  rw [wins,(sharp_law hd _ hh).2.2.1,Ne,zero_test hd B M hM]
  simp [blind_charge]

include hd in
theorem zero_fails : ¬wins d 0 := by
  obtain ⟨T⟩ := ((system hd).nine_center χ skew (system_adj hd) (by decide) (by decide)).2.2
  rw [read_criterion hd T 0 (equivariant (system hd) 0).zero_mem,map_zero]
  exact not_not.mpr rfl

/-- No rational linear test space of dimension less than 64 even
    certifies failure on the fibre of zero over all intertwining charges. -/
theorem rank_bound (h : 0<d) {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (L : Actual.O →ₗ[ℚ] V)
    (hh : ∀ M∈equivariant (system hd) 0, L M=0 → ¬wins d M) :
    64≤Module.finrank ℚ V := by
  obtain ⟨T⟩ := ((system hd).nine_center χ skew (system_adj hd) (by decide) (by decide)).2.2
  have hi : Function.Injective (L.comp (construct hd T)) := by
    intro X Y hxy
    have he : L (construct hd T (X-Y))=0 := by
      rw [map_sub,map_sub]
      exact sub_eq_zero.mpr hxy
    have hn := hh _ (construct_equivariant hd T h _) he
    rw [read_criterion hd T _ (construct_equivariant hd T h _),decode_exact] at hn
    exact sub_eq_zero.mp (not_not.mp hn)
  rw [← coordinate_count]
  exact LinearMap.finrank_le_finrank_of_injective hi

end Signal
end
end KSFinal

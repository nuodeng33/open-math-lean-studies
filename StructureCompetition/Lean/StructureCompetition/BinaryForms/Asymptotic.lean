module

public import StructureCompetition.BinaryForms.Effective

/-! The large-degree ratio classification follows from the quantitative argument, the angular-root theorem and the radial exception. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P : ℝ[X]}

theorem fourier_wave_global (hd : 3≤d) (a : ℝ) : GlobalMaximum d (wave d a) := by
  refine ⟨wave_form d a,wave_feasible d a,?_⟩
  intro Q hq hf
  have ht := pow_le_one₀ (top_nonneg d Q) (top_control hq hf hd).1 (n := 2)
  have he : relativeEnergy d Q≤1 := by
    refine (relative_upper hd hq hf).trans ?_
    rw [←le_sub_iff_add_le',div_le_iff₀ (by positivity)]
    have hh : (2:ℝ)≤d := by exact_mod_cast (show 2≤d by omega)
    rw [mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr ht)
  rw [wave_energy (by omega : 0<d)]
  exact (div_le_one (by positivity : (0:ℝ)<2^(d-1))).mp he

theorem effective_local (hd : 10^6≤d) :
    LocalMaximum d P ↔ Harmonic d P ∨ RadialPoint d P := by
  refine ⟨fun hm => ?_,?_⟩
  · by_cases hn : Nonconstant d P
    · exact .inl (hm.effective_nonconstant hd hn)
    exact .inr (constant_maximum hm hn)
  rintro (⟨a,rfl⟩|hr)
  · exact (fourier_wave_global (by omega) a).localMax
  exact (radial_class (by omega) hr).1.localMax

theorem effective_ratio (hd : 10^6≤d) (hp : Form d P) (hne : P≠0) :
    LocalMinimum d P ↔ Harmonic d ((spectral d P)⁻¹ • P) ∨
      RadialPoint d ((spectral d P)⁻¹ • P) :=
  (normalize_iff hp hne).trans (effective_local hd)

theorem asymptotic_ratio :
    ∀ᶠ d : ℕ in atTop, ∀ P : ℝ[X], Form d P → P≠0 →
      (LocalMinimum d P ↔ Harmonic d ((spectral d P)⁻¹ • P) ∨
        RadialPoint d ((spectral d P)⁻¹ • P)) := by
  filter_upwards [eventually_ge_atTop (10^6)] with d hd P hp hne
  exact effective_ratio hd hp hne

end
end StructureCompetition.BinaryForms

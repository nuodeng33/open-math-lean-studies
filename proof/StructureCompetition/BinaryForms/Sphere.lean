module

public import StructureCompetition.BinaryForms.Metric

/-! Local and global worst targets on the unit sphere for best symmetric rank-one approximation. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P Q : ℝ[X]}

def LocallyWorst (d : ℕ) (P : ℝ[X]) :=
  Form d P ∧ energy d P=1 ∧ ∃ r : ℝ, 0<r ∧ ∀ Q, Form d Q → energy d Q=1 →
    energy d (Q-P)<r → errorSq d Q≤errorSq d P

def GloballyWorst (d : ℕ) (P : ℝ[X]) :=
  Form d P ∧ energy d P=1 ∧ ∀ Q, Form d Q → energy d Q=1 → errorSq d Q≤errorSq d P

theorem error_compare (hp : Form d P) (hu : energy d P=1) (hq : Form d Q) (hv : energy d Q=1) :
    errorSq d Q≤errorSq d P ↔ ratio d P≤ratio d Q := by
  rw [error_unit hu,error_unit hv,sub_le_sub_iff_left,
    sq_le_sq₀ (ratio_pos hp (unit_nonzero hp hu)).le (ratio_pos hq (unit_nonzero hq hv)).le]

theorem worst_iff (hp : Form d P) (hu : energy d P=1) :
    LocallyWorst d P ↔ LocalMinimum d P := by
  constructor
  · rintro ⟨_,_,r,hr,h⟩
    refine ⟨hp,unit_nonzero hp hu,r/4,by positivity,fun Q hq hn hd => ?_⟩
    have hc := h _ (hq.scale _) (energy_unit hq hn)
      ((unit_distance hp hu hq hn).trans_lt (by linarith only [hd]))
    have hi := (error_compare hp hu (hq.scale _) (energy_unit hq hn)).mp hc
    rwa [ratio_scale _ _ (inv_ne_zero (bombieri_pos hq hn).ne')] at hi
  rintro ⟨_,_,r,hr,h⟩
  exact ⟨hp,hu,r,hr,fun Q hq hv hd =>
    (error_compare hp hu hq hv).mpr (h Q hq (unit_nonzero hq hv) hd)⟩

theorem local_targets (hd : 3≤d) (hp : Form d P) (hu : energy d P=1) :
    LocallyWorst d P ↔
      Harmonic d ((spectral d P)⁻¹ • P) ∨ RadialPoint d ((spectral d P)⁻¹ • P) :=
  (worst_iff hp hu).trans (ratio_classification hd hp (unit_nonzero hp hu))

theorem global_targets (hd : 3≤d) (hp : Form d P) (hu : energy d P=1) :
    GloballyWorst d P ↔ Harmonic d ((spectral d P)⁻¹ • P) := by
  obtain ⟨hl,hh⟩ := sharp_ratio hd hp (unit_nonzero hp hu)
  rw [←hh]
  constructor
  · intro h
    have hw := wave_form d 0
    have hn := spectral_unit_ne (wave_spectral (by omega : 0<d) 0)
    have hv := h.2.2 _ (hw.scale _) (energy_unit hw hn)
    rw [error_unit hu,error_unit (energy_unit hw hn),
      ratio_scale _ _ (inv_ne_zero (bombieri_pos hw hn).ne'),wave_ratio (by omega : 0<d),
      sub_le_sub_iff_left] at hv
    exact le_antisymm hv hl
  intro h
  refine ⟨hp,hu,fun Q hq hv => ?_⟩
  rw [error_unit hu,error_unit hv,h,sub_le_sub_iff_left]
  exact (sharp_ratio hd hq (unit_nonzero hq hv)).1

end
end StructureCompetition.BinaryForms

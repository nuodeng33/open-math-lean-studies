module

public import StructureCompetition.BinaryForms.Nuclear

/-! The equality cases in symmetric nuclear and spectral norm duality, including the complete orbital list. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P : ℝ[X]}

theorem nuclear_iff_balance (hp : Form d P) (hu : spectral d P=1) :
    nuclear d P=energy d P ↔ Balanced d P := by
  rw [←supporting_iff]
  constructor
  · intro he
    exact ⟨hp,hu,fun _ hq hf => (pair_le_nuclear _ hq hf).trans_eq he⟩
  intro h
  obtain ⟨Q,hq,hf,he⟩ := (nuclear_max d P).1
  exact le_antisymm (he.symm.trans_le (h.2.2 Q hq hf)) (pair_le_nuclear P hp hu.le)

theorem dual_equality (hp : Form d P) (hn : P≠0) :
    spectral d P*nuclear d P=energy d P ↔ Balanced d ((spectral d P)⁻¹ • P) := by
  have hs := spectral_pos hp hn
  rw [←nuclear_iff_balance (hp.scale _) (normalized_spectral hp hn),nuclear_scale,
    energy_scale,abs_of_pos (inv_pos.mpr hs)]
  field_simp

theorem critical_cases (hd : 3≤d) :
    CriticalPoint d P ↔ RadialPoint d P ∨ SingleAxis d P ∨ DoubleAxis d P ∨ GridPoint d P :=
  critical_iff.trans (balance_iff hd)

theorem dual_cases (hp : Form d P) (hn : P≠0) (hd : 3≤d) :
    spectral d P*nuclear d P=energy d P ↔
      let Q := (spectral d P)⁻¹ • P
      RadialPoint d Q ∨ SingleAxis d Q ∨ DoubleAxis d Q ∨ GridPoint d Q :=
  (dual_equality hp hn).trans (balance_iff hd)

end
end StructureCompetition.BinaryForms

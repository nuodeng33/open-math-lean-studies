module

public import StructureCompetition.Angular.InteriorLevels

/-! At nonzero winding or excess angular range every direction is reached openly. At equality only the common extremal direction fails. -/

@[expose] public section

namespace StructureCompetition.Angular
open Filter Topology Set
noncomputable section

open Real

variable {d : ℕ} {f : ℂ → ℂ} {φ : ℝ → ℝ} {ν : ℤ} {t s : ℝ}

theorem MapData.turn_directions (h : MapData d f φ ν) (hn : ν≠0) (t : ℝ) :
    ray t∈openDirections φ := by
  obtain ⟨a,⟨ha,hb⟩,he⟩ := arc_interior (a := φ 0-2*π) (b := φ 0+2*π)
    (by linarith only [pi_pos]) t
  have hv : φ (-2*π)=φ 0-(ν:ℝ)*(2*π) := by
    have hh := h.winding (-2*π)
    rw [show -2*π+2*π=0 by ring] at hh
    linarith only [hh]
  have hh : φ (2*π)=φ 0+(ν:ℝ)*(2*π) := by simpa only [zero_add] using h.winding 0
  suffices ∃ s, φ s=a ∧ Crossing φ s by
    obtain ⟨s,hs,hc⟩ := this
    exact ⟨a,⟨s,hc,hs⟩,he⟩
  rcases lt_or_gt_of_ne hn with hl|hl
  · have hp : (ν:ℝ)≤ -1 := by exact_mod_cast (show ν≤ -1 by omega)
    have ht := mul_le_mul_of_nonneg_right hp two_pi_pos.le
    exact h.crosses (show φ (2*π)<a by linarith only [hh,ha,ht])
      (show a<φ (-2*π) by linarith only [hv,hb,ht])
  have hp : (1:ℝ)≤ν := by exact_mod_cast (show 1≤ν by omega)
  have ht := mul_le_mul_of_nonneg_right hp two_pi_pos.le
  exact h.crosses (show φ (-2*π)<a by linarith only [hv,ha,ht])
    (show a<φ (2*π) by linarith only [hh,hb,ht])

def AtThreshold (φ : ℝ → ℝ) (ν : ℤ) := ν=0 ∧ amplitude φ=2*π

theorem MapData.above (h : MapData d f φ ν) (hn : ¬AtThreshold φ ν) (t : ℝ) :
    ray t∈openDirections φ := by
  by_cases he : ν=0
  · subst ν
    have hh := (h.zero_winding_iff h.form h.degree).mp h.onto
    rw [h.zero_directions]
    exact arc_interior (lt_of_le_of_ne hh (fun hv => hn ⟨rfl,hv.symm⟩)) t
  exact h.turn_directions he t

theorem MapData.extreme_missing (h : MapData d f φ ν) (he : AtThreshold φ ν) :
    ray (bottom φ)∉openDirections φ := by
  obtain ⟨rfl,ha⟩ := he
  rw [h.zero_directions]
  rintro ⟨s,⟨hs,hs'⟩,eq⟩
  have hv := turn_gap eq.symm hs
  unfold amplitude at ha
  linarith only [ha,hs',hv]

theorem MapData.directions_iff (h : MapData d f φ ν) :
    (∀ t, ray t∈openDirections φ) ↔ ¬AtThreshold φ ν :=
  ⟨fun hs he => h.extreme_missing he (hs _),h.above⟩

end
end StructureCompetition.Angular

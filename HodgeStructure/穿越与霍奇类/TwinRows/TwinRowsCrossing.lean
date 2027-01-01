import TwinRowsNear

namespace TwinRows

open Finset Function Filter Topology
open scoped Classical

theorem small_time {P : ℝ → Prop} (h : ∀ᶠ t in 𝓝 0, P t) :
    ∃ t, 0 < t ∧ t < 1 ∧ P t := by
  have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 := eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  exact (h2.and (h1.and (h.filter_mono nhdsWithin_le_nhds))).exists

theorem cross_pos {t : ℝ} (h : 0 < t) (ht : t < 1) :
    Int.fract t = t ∧ Int.fract t ≠ 0 :=
  have hl := Int.fract_eq_self.mpr ⟨h.le,ht⟩
  ⟨hl,hl.symm ▸ h.ne'⟩

theorem cross_neg {t : ℝ} (h : 0 < t) (ht : t < 1) :
    Int.fract (-t) = 1 - t ∧ Int.fract (-t) ≠ 0 := by
  have hh : Int.fract (-t) = 1 - t := calc
    _ = Int.fract (1 + -t) := (Int.fract_one_add (-t)).symm
    _ = 1-t := Int.fract_eq_self.mpr ⟨by linarith,by linarith⟩
  rw [hh]
  exact ⟨rfl,by linarith⟩

end TwinRows

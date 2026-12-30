import KSFinalReTable

namespace KSFinal
noncomputable section
namespace RamifiedEight
open SpectralMenu StructureCompetition SupportChoice RamifiedJet
open scoped Classical

variable {K : Type} [Field K] {E H c j e i : ℕ}

theorem intrinsic_table (K : Type) [Field K] (hH : 0 < H) (hj : 0 < j) (c : ℕ) :
    Intrinsic (ok K 8 H c) j (if peak j * H ≤ c then 0 else 1) := by
  have hi := (intrinsic K (by decide : 0 < 8) hH hj c).1
  split
  · rename_i h
    rw [ite_eq_left ((peak_exact hH hj).2 h)] at hi
    exact hi
  · rename_i h
    rw [ite_eq_right (mt (peak_exact hH hj).1 h)] at hi
    exact hi

theorem gap_one (K : Type) [Field K] (hH : 0 < H)
    (lo : 8 * H ≤ c) (hi : c < 840 * H) :
    Gamma (rows (axes (ok K 8 H c))) (marks 8) = 1 := by
  apply axes_gap _ (by decide)
  · rw [← covers_large _ (by decide : 0 < 8) (le_refl 8)]
    exact (covers_peak K hH (by decide : 0<8)).mpr lo
  · rw [covers_peak K hH Nat.one_pos]
    exact not_le_of_gt hi

theorem table (K : Type) [Field K] (c : ℕ) :
    Intrinsic (ok K 8 64 c) 1 (if 53760 ≤ c then 0 else 1) ∧
    Intrinsic (ok K 8 64 c) 2 (if 2240 ≤ c then 0 else 1) ∧
    Intrinsic (ok K 8 64 c) 3 (if 1536 ≤ c then 0 else 1) ∧
    (∀ j ≥ 4, Intrinsic (ok K 8 64 c) j (if 512 ≤ c then 0 else 1)) := by
  refine ⟨intrinsic_table K (by decide : 0 < 64) (by decide : 0 < 1) c,
    intrinsic_table K (by decide : 0 < 64) (by decide : 0 < 2) c,
    intrinsic_table K (by decide : 0 < 64) (by decide : 0 < 3) c,?_⟩
  intro j hj
  have hi := intrinsic_table K (by decide : 0 < 64) (by omega : 0 < j) c
  have hp : peak j = 8 := by
    unfold peak
    split_ifs <;> omega
  rw [hp] at hi
  exact hi

end RamifiedEight
end
end KSFinal

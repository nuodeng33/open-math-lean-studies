import KSFinalQjJet
import KSFinalReShadow

namespace KSFinal
noncomputable section
namespace QuarticJet
open Polynomial

variable {R : Type*} [CommRing R] {H : ℕ} {u b c d e : R}

variable {K : Type} [Field K] {E q j : ℕ}

/-- A selected lift must solve the translated horizontal equation.
A competing line on the quartic would make this test invalid. -/
def allowed (H : ℕ) (β : Fin E → RamifiedJet.Jet K q) (r : ℕ) (i : Fin E) : Prop :=
  0 < r ∧
  (¬ ∃ b c d w, Lift H (RamifiedJet.t K q ^ r) b c d w) ∧
  ∃ z, (z - β i) ^ (i.val+1) = RamifiedJet.t K q ^ r

theorem allowed_eq (H : ℕ) (β : Fin E → RamifiedJet.Jet K q) :
    allowed H β = RamifiedEight.ok K E H q := by
  funext r i
  apply propext
  unfold allowed RamifiedEight.ok
  rw [exact_order]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z-β i,hz⟩
  · rintro ⟨z,hz⟩
    exact ⟨z+β i,by rw [add_sub_cancel_right,hz]⟩

theorem exact_table (hH : 0 < H) (hj : 0 < j) (β : Fin 8 → RamifiedJet.Jet K q) :
    SpectralMenu.Intrinsic (allowed H β) j
      (if RamifiedEight.peak j * H ≤ q then 0 else 1) := by
  rw [allowed_eq]
  exact RamifiedEight.intrinsic_table K hH hj q

theorem intrinsic_gap (hH : 0 < H) (β : Fin 8 → RamifiedJet.Jet K q)
    (hl : 8 * H ≤ q) (hu : q < 840 * H) :
    StructureCompetition.Gamma (SupportChoice.rows (SpectralMenu.axes (allowed H β)))
      (SpectralMenu.marks 8) = 1 := by
  rw [allowed_eq]
  exact RamifiedEight.gap_one K hH hl hu

end QuarticJet
end
end KSFinal

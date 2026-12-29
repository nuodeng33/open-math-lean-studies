import AxisFull

noncomputable section
namespace Axis
variable {ι : Type} [Fintype ι]

abbrev Slots := Option (Fin 20)

theorem single21 {v : Ball ι} (hv : Active v) {k : ℕ} :
    (∃ T : Option (Fin k) → Slots → Ball ι, detects Unit T) ↔ 5 ≤ k := by
  rw [oneComponent hv]
  simp only [Slots,Fintype.card_option,Fintype.card_fin]
  constructor
  · intro h
    by_contra! hk
    have t := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 4 by omega)
    omega
  · intro h
    exact le_trans (by decide : 20+1 ≤ 2^5) (Nat.pow_le_pow_right (by decide) h)

theorem union21 {v : Ball ι} (hv : Active v) {k : ℕ} :
    (∃ T : Fin k → Slots → Ball ι, detects (Fin 20) T) ↔ 1048576 ≤ k := by
  rw [sharpCost hv,Fintype.card_fin,Fintype.card_fin]
  rfl

theorem sixVsMillion {v : Ball ι} (hv : Active v) :
    (∃ T : Option (Fin 5) → Slots → Ball ι, detects Unit T) ∧
    (¬ ∃ T : Option (Fin 4) → Slots → Ball ι, detects Unit T) ∧
    (∀ k, (∃ T : Fin k → Slots → Ball ι, detects (Fin 20) T) ↔ 1048576 ≤ k) ∧
    ∀ (J : Type) [Fintype J] (E : J → Finset (Edge Slots))
      (R : J → (Slots → Ball ι) → ℝ), (∀ j x, 0 < R j x) →
      ((∃ x, score E R x = 0) ↔ ∃ s, score E R (along v ∘ anchor s) = 0) := by
  refine ⟨(single21 hv).mpr le_rfl,mt (single21 hv).mp (by decide),
    fun _ => union21 hv,?_⟩
  intro J _ E R hr
  exact reads (uniformSize J hv) hr

end Axis

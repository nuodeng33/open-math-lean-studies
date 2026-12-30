import KSFinalQjJacobian
import KSFinalRjOrder

namespace KSFinal
noncomputable section
namespace QuarticJet
open Polynomial

variable {R : Type*} [CommRing R] {H : ℕ} {u b c d e : R}

theorem vertical (K : Type*) [Field K] (e q H : ℕ) :
    (∃ b c d w, Lift H (RamifiedJet.t K q ^ e) b c d w) ↔ q < e * H := by
  rw [exact_order, ← pow_mul, RamifiedJet.monomial_zero]

theorem horizontal (K : Type*) [Field K] {e q a H : ℕ}
    (hH : 0 < H) (β : RamifiedJet.Jet K q)
    (hn : ¬ ∃ b c d w, Lift H (RamifiedJet.t K q ^ e) b c d w) :
    (∃ z, (z - β) ^ a = RamifiedJet.t K q ^ e) ↔ a ∣ e := by
  rw [vertical, not_lt] at hn
  have he : e ≤ q := (Nat.le_mul_of_pos_right e hH).trans hn
  rw [← RamifiedJet.root_iff K he]
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z-β,hz⟩
  · rintro ⟨z,hz⟩
    exact ⟨z+β,by rw [add_sub_cancel_right,hz]⟩

end QuarticJet
end
end KSFinal

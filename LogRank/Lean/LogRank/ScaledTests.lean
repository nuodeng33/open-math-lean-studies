module

public import LogRank.ScaledResidual

/-! The price depends on how often the test is split, independently of the word length. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Rounds

open Finset Matrix Real Filter
variable {I X Y Z L : Type} {b n k d t m c r j : ℕ}

open Jet Compression
open scoped Classical
variable {V V' : Type} [Fintype Z] [Fintype I] [Fintype V] [Fintype V']
    {z : X → Z → ℝ} {z' : X → V → ℝ} {z'' : X → V' → ℝ}
    {T U : X → Finset Y}

open Square


def slotCost (t b : ℕ) : ℝ := 4^t * ((↑(b^16):ℝ)⁻¹)^2

theorem slotCost_nn (t b : ℕ) : 0 ≤ slotCost t b := by unfold slotCost; positivity

theorem slotCost_next (t b : ℕ) :
    2 * (slotCost t b + ((↑(b^16):ℝ)⁻¹)^2) ≤ slotCost (t+1) b := by
  rw [slotCost,slotCost,pow_succ _ t]
  have h := le_mul_of_one_le_left (sq_nonneg ((↑(b^16):ℝ)⁻¹))
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n := t))
  linarith only [h]

def SafeRead (e : Recoding z z' d) (P : X → Y → Matrix (Key Z d) I ℝ)
    (U : X → Finset Y) (t b : ℕ) := ∀ x, ∀ y ∈ U x, ∀ (A : ℝ), 1 ≤ A →
  ∀ H : Square.Op V d, Moment.Contractive H →
    (∀ i, (damp V d A * H).col i ∈ positive z' x) → ∀ s ≤ t, (s:ℝ) ≤ A →
      Square.measure (e.opᵀ * (damp V d A * H)) (P x y) s ≤ slotCost t b * Angle.mass H

def NextTest (z : X → Z → ℝ) (R : X → Square.Op Z d) (b : ℕ)
    (P : X → Y → Matrix (Key Z d) I ℝ) (U : X → Finset Y) :=
  ∀ x, ∀ y ∈ U x, Moment.opLE
    (F ((2:ℝ) • z) x * spun (B ((2:ℝ) • z) R (liftSize b) x *
      spread (damp Z d 2 * P x y))) ((↑(b^16):ℝ)⁻¹)

end LogRank.Rounds

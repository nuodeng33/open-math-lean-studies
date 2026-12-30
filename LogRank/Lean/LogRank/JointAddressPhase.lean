module

public import LogRank.JointAddressTwist
public import LogRank.WalshTransform
public import LogRank.RelayCover

/-! Translation of a Walsh table has an exact sign correction even for perturbed real entries. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.JointAddress

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open PairBlock Angle SlotMove SlotMenu SlotMix PairLaw
variable {D L M T : Type} {s g ℓ : ℕ} {t ε : ℝ}

open Paths

abbrev Letters (m d : ℕ) := Fin m → Bits d

def entry (u v : Bits d) : ℝ := signed (SlotTable.parity d) u v

theorem entry_sq (u v : Bits d) : entry u v ^ 2 = 1 :=
  Angle.sign_square _ _ _

theorem entry_char (u v : Bits d) : entry u v = character u v := by
  rw [entry,SlotTable.signed_parity]
  rfl

theorem translate (u v x y : Bits d) :
    entry u y * entry x (Walsh.plus v y) * entry (Walsh.plus u x) (Walsh.plus v y) =
      entry u v := by
  have h₁ := entry_sq u y
  have h₂ := entry_sq x (Walsh.plus v y)
  simp only [entry_char] at h₁ h₂ ⊢
  rw [Walsh.add_char,Walsh.char_add u]
  calc
    _ = character u v * (character u y)^2 * (character x (Walsh.plus v y))^2 := by ring
    _ = _ := by rw [h₁,h₂,mul_one,mul_one]

theorem error (u v x y : Bits d) (z : ℝ) :
    |entry u v - entry u y * entry x (Walsh.plus v y) * z| =
      |entry (Walsh.plus u x) (Walsh.plus v y) - z| := by
  have ha (w w' : Bits d) : |entry w w'| = 1 :=
    (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs,entry_sq,one_pow])
  rw [← translate u v x y,← mul_sub,abs_mul,abs_mul,ha,ha,one_mul,one_mul]

end LogRank.JointAddress

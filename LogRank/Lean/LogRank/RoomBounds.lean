module

public import LogRank.ProbeExtension

/-! Counting coordinates in the dictionary and auxiliary array. -/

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


set_option exponentiation.threshold 10000

theorem wide.keys_card (h : wide d c b) (hz : Fintype.card Z ≤ b^c) :
    Fintype.card (Key Z d) ≤ b^keys d c :=
  (key_count Z d).trans (word_price (le_trans (by decide) h.1) h.2.1 hz)

theorem wide.new_dims (h : wide d c b) (hz : Fintype.card Z ≤ b^c)
    (hi : Fintype.card I ≤ b^c) :
    Fintype.card (W Z d) ≤ b^jump d c ∧
    Fintype.card (Key Z d × I) ≤ b^jump d c := by
  simp only [Jet.W,Fintype.card_sum,Fintype.card_prod]
  have hb : 2 ≤ b := le_trans (by decide) h.1
  exact ⟨(width_step hb hz (h.keys_card hz)).1,(width_step hb hi (h.keys_card hz)).2⟩

theorem wide.room (h : wide d c b) (hz : Fintype.card Z ≤ b^c)
    (hi : Fintype.card I ≤ b^c) :
    Room (Key Z d) (Key (W Z d) d × I) (b^16) := by
  have h₁ := h.keys_card hz
  have h₂ := (key_count (W Z d) d).trans
    (word_price (le_trans (by decide) h.1) h.2.1 (h.new_dims hz hi).1)
  have hx := room_numeric h (stage_volume (le_trans (by decide) h.1) hi h₁ h₂)
  simpa only [Room,Compression.ambient,Fintype.card_prod,Nat.cast_mul] using hx

def liftSize (b : ℕ) : ℝ := (↑(b^16):ℝ)^32

theorem liftSize_sq (b : ℕ) : (liftSize b)^2 = (↑(b^16):ℝ)^64 := by
  rw [liftSize,← pow_mul]

end LogRank.Rounds

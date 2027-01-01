module

public import LogRank.SlalomResponse

/-! Asymmetric matching from one prescribed direction and two separate list prices. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Slalom

open Finset Matrix Jet Moment Compression
open scoped Classical

variable {H L Z Y : Type} [Fintype H] [Fintype L] [Fintype Z]
    {Q : Matrix Z (H × L) ℝ} {V : Finset Y}
    {d t b e k q p j E F : ℕ}

variable {v : V → H → ℝ} {w : V → L → ℝ}

/-- The right-register charge may use its intrinsic rank or the lift through the test. -/
theorem no_tests (hV : V.Nonempty) (hQ : Contractive Q)
    (h : MatchScale.Room d e b) (ht : t = b^(8*d)) (hp : width d E ^ depth d F ≤ t)
    (hl : listRank v ≤ b^E)
    (hr : listRank w ≤ b^F ∨ 2 * Angle.mass Q * ((t^d:ℕ):ℝ)^2 ≤ (b:ℝ)^F)
    {B : V → Matrix H L ℝ} {c : V → Z → ℝ}
    (hv : ∀ i, v i ⬝ᵥ v i = 1) (hw : ∀ i, w i ⬝ᵥ w i = 1)
    (ha : ∀ i, (B i)ᵀ *ᵥ v i = w i)
    (hb : ∀ i, opLE (B i) 2)
    (hc : ∀ i, c i ⬝ᵥ c i ≤ ((t^d:ℕ):ℝ)^2)
    (hf : ∀ i, flat (B i) = Qᵀ *ᵥ c i)
    (htail : ∀ j : V, (∑ i : V,
      if 1/(t:ℝ)^(2*d+12) < test Q (tens (v i) (w j)) then (1:ℝ) else 0)
      ≤ 2 * Real.exp (-(t:ℝ)^(2*d+3)) * V.card) : False := by
  let C : Lens.Left.Witness Q d t V :=
    ⟨v, w, B, c, hv, hw, ha, hb, hc, hf, Lens.split_tail hv htail⟩
  have hs := room_of_powers h ht hp
  rcases hr with hr|hr
  · exact impossible C hV hQ hs hl hr (width_le d E) (le_refl (depth d F))
  exact impossible_mass C hV hQ hs hl hr (width_le d E) (le_refl (depth d F))

/-- After swapping the registers, the right charge may use its intrinsic rank or the lift through the test. -/
theorem no_tests_swap (hV : V.Nonempty) (hQ : Contractive Q)
    (h : MatchScale.Room d e b) (ht : t = b^(8*d)) (hp : width d E ^ depth d F ≤ t)
    (hl : listRank v ≤ b^F)
    (hr : listRank w ≤ b^E ∨ 2 * Angle.mass Q * ((t^d:ℕ):ℝ)^2 ≤ (b:ℝ)^E)
    {B : V → Matrix H L ℝ} {c : V → Z → ℝ}
    (hv : ∀ i, v i ⬝ᵥ v i = 1) (hw : ∀ i, w i ⬝ᵥ w i = 1)
    (ha : ∀ i, (B i)ᵀ *ᵥ v i = w i)
    (hb : ∀ i, opLE (B i) 2)
    (hc : ∀ i, c i ⬝ᵥ c i ≤ ((t^d:ℕ):ℝ)^2)
    (hf : ∀ i, flat (B i) = Qᵀ *ᵥ c i)
    (htail : ∀ j : V, (∑ i : V,
      if 1/(t:ℝ)^(2*d+12) < test Q (tens (v i) (w j)) then (1:ℝ) else 0)
      ≤ 2 * Real.exp (-(t:ℝ)^(2*d+3)) * V.card) : False := by
  let C : Lens.Left.Witness Q d t V :=
    ⟨v, w, B, c, hv, hw, ha, hb, hc, hf, Lens.split_tail hv htail⟩
  have hs := room_of_powers h ht hp
  rcases hr with hr|hr
  · exact impossible_swap C hV hQ hs hr hl (width_le d E) (le_refl (depth d F))
  exact impossible_mass_swap C hV hQ hs hr hl (width_le d E) (le_refl (depth d F))

end LogRank.Slalom

module

public import LogRank.LensLeftStage

/-! One-sided matching for a prescribed list of left directions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Lens.Left

open Finset Real Matrix Jet Moment Compression
open scoped Classical

variable {d t e r : ℕ}
variable {H L Z Y : Type} [Fintype H] [Fintype L] [Fintype Z]
    {Q : Matrix Z (H × L) ℝ} {V : Finset Y}
    {v : V → H → ℝ} {w : V → L → ℝ}

/-- A test in each fixed right direction may fail on an exponentially small section. -/
theorem no_tests (hs : Frost.Scale d e t) (hr : r ≤ t^e)
    (hV : V.Nonempty) (hQ : Contractive Q) (hm : Angle.mass Q ≤ r)
    {B : V → Matrix H L ℝ} {c : V → Z → ℝ}
    (hvr : listRank v ≤ r)
    (hv : ∀ i, v i ⬝ᵥ v i = 1) (hw : ∀ i, w i ⬝ᵥ w i = 1)
    (ha : ∀ i, (B i)ᵀ *ᵥ v i = w i)
    (hb : ∀ i, opLE (B i) 2)
    (hc : ∀ i, c i ⬝ᵥ c i ≤ ((t^d:ℕ):ℝ)^2)
    (hf : ∀ i, flat (B i) = Qᵀ *ᵥ c i)
    (htail : ∀ j : V, (∑ i : V,
      if 1/(t:ℝ)^(2*d+12) < test Q (tens (v i) (w j)) then (1:ℝ) else 0)
      ≤ 2 * exp (-(t:ℝ)^(2*d+3)) * V.card) : False :=
  Lens.Left.impossible hs hr hV hQ hm
    ⟨v, w, B, c, hv, hw, ha, hb, hc, hf, Lens.split_tail hv htail⟩ hvr

end LogRank.Lens.Left

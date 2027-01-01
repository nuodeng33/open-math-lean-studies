module

public import LogRank.SlalomModels

/-! Exact input ranks can be replaced by dictionary and coefficient prices. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Slalom

open Finset Matrix Jet Moment Compression
open scoped Classical

variable {H L Z Y : Type} [Fintype H] [Fintype L] [Fintype Z]
    {Q : Matrix Z (H × L) ℝ} {V : Finset Y}
    {d t b e k q p j E F : ℕ}

theorem Room.two (h : Room d b t k q) : 2 ≤ b :=
  le_trans (by decide) h.base.large

theorem Room.pos (h : Room d b t k q) : 0 < t :=
  h.base.pos.trans_le ((Frost.power_ge h.base).trans_eq h.precision.symm)

theorem impossible_priced (C : Lens.Left.Witness Q d t V) (hV : V.Nonempty)
    (hQ : Contractive Q) (h : Room d b t k q)
    (hleft : Priced C.v (MatchScale.length d) b E)
    (hright : Priced C.w (MatchScale.length d) b F)
    (he : E * MatchScale.length d ≤ k) (hf : F * MatchScale.length d + 1 ≤ q) :
    False := by
  have : Nonempty V := hV.coe_sort
  exact impossible_of_price C.left C.right h.two h.positive h.slots hleft hright he hf
    (stages C hQ h.base h.precision h.positive h.powers)

theorem impossible_priced_swap (C : Lens.Left.Witness Q d t V) (hV : V.Nonempty)
    (hQ : Contractive Q) (h : Room d b t k q)
    (hright : Priced C.w (MatchScale.length d) b E)
    (hleft : Priced C.v (MatchScale.length d) b F)
    (he : E * MatchScale.length d ≤ k) (hf : F * MatchScale.length d + 1 ≤ q) :
    False := by
  have : Nonempty V := hV.coe_sort
  have hh := stages C hQ h.base h.precision h.positive h.powers
  exact impossible_of_price C.right C.left h.two h.positive h.slots hright hleft he hf
    (fun i hi => Acts.swap (hh i hi))

theorem impossible_mass (C : Lens.Left.Witness Q d t V) (hV : V.Nonempty)
    (hQ : Contractive Q) (h : Room d b t k q)
    (hleft : listRank C.v ≤ b^E)
    (hright : 2 * Angle.mass Q * ((t^d:ℕ):ℝ)^2 ≤ (b:ℝ)^F)
    (he : E * MatchScale.length d ≤ k) (hf : F * MatchScale.length d + 1 ≤ q) :
    False :=
  impossible_priced C hV hQ h (Priced.rank hleft _) (generated_right C h.pos hright) he hf

theorem impossible_mass_swap (C : Lens.Left.Witness Q d t V) (hV : V.Nonempty)
    (hQ : Contractive Q) (h : Room d b t k q)
    (hright : 2 * Angle.mass Q * ((t^d:ℕ):ℝ)^2 ≤ (b:ℝ)^E)
    (hleft : listRank C.v ≤ b^F)
    (he : E * MatchScale.length d ≤ k) (hf : F * MatchScale.length d + 1 ≤ q) :
    False :=
  impossible_priced_swap C hV hQ h (generated_right C h.pos hright) (Priced.rank hleft _) he hf

end LogRank.Slalom

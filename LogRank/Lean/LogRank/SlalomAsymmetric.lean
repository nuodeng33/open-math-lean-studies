module

public import LogRank.SlalomLens

/-! Either side may be the smaller one in a one-sided matching witness. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Slalom

open Finset Matrix Jet Moment Compression
open scoped Classical

variable {H L Z Y : Type} [Fintype H] [Fintype L] [Fintype Z]
    {Q : Matrix Z (H × L) ℝ} {V : Finset Y}
    {d t b e k q p j E F : ℕ}

/-- A convenient power range. The detector parameters retain the Frost convention. -/
structure Room (d b t k q : ℕ) : Prop where
  base : MatchScale.Room d 0 b
  precision : t = b^(8*d)
  positive : 0 < k
  powers : k^q ≤ t
  slots : (k+6)*q+4 ≤ d*(t^d)^2

theorem impossible (C : Lens.Left.Witness Q d t V) (hV : V.Nonempty)
    (hQ : Contractive Q) (h : Room d b t k q)
    (hleft : listRank C.v ≤ b^E) (hright : listRank C.w ≤ b^F)
    (he : E * MatchScale.length d ≤ k) (hf : F * MatchScale.length d + 1 ≤ q) :
    False := by
  have : Nonempty V := hV.coe_sort
  exact rank_obstruction C.left C.right (by linarith only [h.base.real] : 2 ≤ (b:ℝ))
    h.positive h.slots (by exact_mod_cast hleft) (by exact_mod_cast hright) he hf
    (stages C hQ h.base h.precision h.positive h.powers)

theorem impossible_swap (C : Lens.Left.Witness Q d t V) (hV : V.Nonempty)
    (hQ : Contractive Q) (h : Room d b t k q)
    (hright : listRank C.w ≤ b^E) (hleft : listRank C.v ≤ b^F)
    (he : E * MatchScale.length d ≤ k) (hf : F * MatchScale.length d + 1 ≤ q) :
    False := by
  have : Nonempty V := hV.coe_sort
  have hh := stages C hQ h.base h.precision h.positive h.powers
  exact rank_obstruction C.right C.left (by linarith only [h.base.real] : 2 ≤ (b:ℝ))
    h.positive h.slots (by exact_mod_cast hright) (by exact_mod_cast hleft) he hf
    (fun i hi => Acts.swap (hh i hi))

end LogRank.Slalom

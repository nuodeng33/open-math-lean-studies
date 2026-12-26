module

public import TensorFrontiers.TR10.Cubic.Normalize.Weights

/-!
# Normalizing any symmetric cubic border degeneration

The compactness argument uses an invertible minor to recover the square
span in the limit. A collision would supply a nonradial tangent through a
common affine chart. Once the labels are matched, the weights and a single
constant coordinate can be normalized together, producing an unrestricted
nonzero scale tending to zero. The ambient dimension may exceed the number
of summands.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TensorFrontiers.TR10.Cubic

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
  {n : ℕ} {T : Cube ι} {p : κ → ι → ℂ} {c : κ → ℂ}

theorem escape_of_symBorder (e : Fin n ≃ ι) (h : Rigid T p c)
    (hb : SymBorder (encode e T) (Fintype.card κ)) : Nonempty (Escape T p c) := by
  obtain ⟨_, _, hu⟩ := Normalize.initial e T hb
  obtain ⟨_, _, hz, hp⟩ := Normalize.matched h hu
  exact Normalize.escape_of_matched h hz hp

theorem not_symBorder_of_no_escape (e : Fin n ≃ ι) (h : Rigid T p c)
    (hne : ¬ Nonempty (Escape T p c)) : ¬ SymBorder (encode e T) (Fintype.card κ) :=
  fun hb => hne (escape_of_symBorder e h hb)

end TensorFrontiers.TR10.Cubic

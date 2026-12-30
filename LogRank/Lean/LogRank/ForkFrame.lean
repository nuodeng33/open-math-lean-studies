module

public import LogRank.ForkTest

/-! Real characters with a symmetric orthogonal character table. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fork

open Finset
open scoped Classical

structure Frame (G : Type) [Fintype G] [AddCommGroup G] where
  char : G → G → ℝ
  mult : ∀ x y g, char (x+y) g = char x g * char y g
  symm : ∀ x y, char x y = char y x
  gram : ∀ x y, (∑ g, char x g * char y g) =
    if x = y then (Fintype.card G : ℝ) else 0

variable {G L : Type} [Fintype G] [AddCommGroup G]

def fourier (W : Frame G) (f : G → L → ℝ) (x : G) (l : L) :=
  (Fintype.card G:ℝ)⁻¹ * ∑ g, W.char x g * f g l

end LogRank.Fork

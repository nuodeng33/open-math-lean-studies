import SwJordan

namespace ScaleWords

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
variable {F : Submodule K (Module.End K V)}
variable {S T : Set (Module.End K V)} {x y : Module.End K V}

inductive SquareSpan (S : Set (Module.End K V)) : Module.End K V → Prop
  | zero : SquareSpan S 0
  | square {x : Module.End K V} (p : x ∈ S) : SquareSpan S (x*x)
  | add {x y : Module.End K V} (a : SquareSpan S x) (b : SquareSpan S y) :
      SquareSpan S (x+y)
  | scale {x : Module.End K V} (c : K) (a : SquareSpan S x) : SquareSpan S (c • x)

theorem use_squares (u : SquareSpan T y) (h : ∀ z ∈ T, x*(z*z) ∈ F) : x*y ∈ F := by
  induction u with
  | zero => rw [mul_zero]; exact F.zero_mem
  | square p => exact h _ p
  | add _ _ il ir => rw [mul_add]; exact F.add_mem il ir
  | scale c _ i => rw [mul_smul_comm]; exact F.smul_mem c i

theorem close_one (u : SquareSpan T 1) (h : ∀ z ∈ T, x*(z*z) ∈ F) : x ∈ F := by
  have r := use_squares u h
  rwa [mul_one] at r

end ScaleWords

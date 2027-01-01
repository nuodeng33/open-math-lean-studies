import OpenMatchSplit
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace OpenMatch

open Finset

variable {ι : Type*} [DecidableEq ι]
variable {s : Finset ι} {p q : ι → ι} {x y : ι}

open scoped Classical

noncomputable def bit (s : Finset ι) (p q : ι → ι) : ℚ :=
  if Linked s p q then 1 else 0

omit [DecidableEq ι] in
theorem hit (h : Linked s p q) : bit s p q = 1 := by
  simp [bit,h]

omit [DecidableEq ι] in
theorem miss (h : ¬ Linked s p q) : bit s p q = 0 := by
  simp [bit,h]

theorem bit_drop (hp : Pairs s p) (hq : Pairs s q)
    (hx : x ∈ s) (hy : y ∈ s) (he : q x = y) (hd : p x ≠ y) :
    bit s p q = bit (dropPair s x y) (splice p x y) q := by
  simp only [bit,linked_splice hp hq hx hy he hd]

end OpenMatch

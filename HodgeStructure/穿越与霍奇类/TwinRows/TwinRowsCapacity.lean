import TwinRowsBound

namespace TwinRows

open Function Finset
open scoped Classical

variable {I J P H K : Type*} [Field K] [AddCommGroup H] [Module K H]
    (blk : P → J) (x : P → H) (v : I → H)
variable (s : Sample (K := K) v x) (hv : LinearIndependent K v)

variable [Fintype I] [Fintype P]

variable [Fintype J]
def chosen (a : I → Bool) (b : Bool) (i : I) : P := s.pos (i,flip a b i)

include hv
omit [Fintype I] [Fintype P] in
theorem separate (a : I → Bool) :
    Injective (fun p : Bool × I => chosen x v s a p.1 p.2) := by
  rintro ⟨b,i⟩ ⟨c,j⟩ h
  have h' := cross a (i := i) (j := j) (b := b) (c := c) (positions x v s hv h)
  exact Prod.ext h'.1 h'.2

theorem two_lists (hc : cancels blk x) :
    ∃ a, ∀ b j, (fibre (blk ∘ chosen x v s a b) j).card ≤ (fibre blk j).card / 2 :=
  bounded _ _ (width blk x v s hv hc)

end TwinRows

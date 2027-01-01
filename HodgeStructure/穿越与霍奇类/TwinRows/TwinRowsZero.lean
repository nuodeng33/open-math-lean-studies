import TwinRowsGroup

namespace TwinRows

open Function Finset
open scoped Classical

variable {I J P H K : Type*} [Field K] [AddCommGroup H] [Module K H]
    (blk : P → J) (x : P → H) (v : I → H)
variable (s : Sample (K := K) v x) (hv : LinearIndependent K v)

variable [Fintype I] [Fintype P]

include hv
theorem whole (hx : cancels blk x) (j : J)
    (hc : (fibre (blk ∘ s.pos) j).card = (fibre blk j).card) :
    ∃ n : ℕ, (fibre blk j).card = n * 2 := by
  have hz := weights_zero blk x v s hv hx j hc
  rw [← hc,bundled blk x v s j hz,card_product,card_univ,Fintype.card_bool]
  exact ⟨_,rfl⟩

theorem width (hx : cancels blk x) (j : J) :
    (fibre (blk ∘ s.pos) j).card ≤ ((fibre blk j).card / 2) * 2 := by
  rcases (fits blk x v s hv j).eq_or_lt with h | h
  · obtain ⟨n,hn⟩ := whole blk x v s hv hx j h
    omega
  · omega

end TwinRows

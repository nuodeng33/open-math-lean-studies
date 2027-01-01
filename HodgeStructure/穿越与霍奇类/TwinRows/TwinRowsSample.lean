import TwinRowsCuts

namespace TwinRows

open Function Finset
open scoped Classical

variable {I J P H K : Type*} [Field K] [AddCommGroup H] [Module K H]
    (blk : P → J) (x : P → H) (v : I → H)
variable (s : Sample (K := K) v x) (hv : LinearIndependent K v)

variable [Fintype I] [Fintype P]

theorem subset (j : J) :
    (fibre (blk ∘ s.pos) j).image s.pos ⊆ fibre blk j := by
  intro u hu
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
  exact (in_fibre _ _ _).mpr ((in_fibre (blk ∘ s.pos) p j).mp hp)

include hv in
theorem fits (j : J) :
    (fibre (blk ∘ s.pos) j).card ≤ (fibre blk j).card := by
  rw [← card_image_of_injective _ (positions x v s hv)]
  exact card_le_card (subset blk x v s j)

include hv in
theorem fill (j : J) (hc : (fibre (blk ∘ s.pos) j).card = (fibre blk j).card) :
    (fibre (blk ∘ s.pos) j).image s.pos = fibre blk j := by
  apply Finset.eq_of_subset_of_card_le (subset blk x v s j)
  rw [card_image_of_injective _ (positions x v s hv),hc]

end TwinRows

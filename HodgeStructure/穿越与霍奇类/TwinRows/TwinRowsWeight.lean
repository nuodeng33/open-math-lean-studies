import Mathlib.Algebra.Module.BigOperators
import TwinRowsSample

namespace TwinRows

open Function Finset
open scoped Classical

variable {I J P H K : Type*} [Field K] [AddCommGroup H] [Module K H]
    (blk : P → J) (x : P → H) (v : I → H)
variable (s : Sample (K := K) v x) (hv : LinearIndependent K v)

variable [Fintype I] [Fintype P]

noncomputable def weight (j : J) (i : I) : K :=
  ∑ b : Bool, if blk (s.pos (i,b)) = j then s.coeff (i,b) else 0

omit [Fintype P] in
theorem weighted (j : J) :
    (∑ p ∈ fibre (blk ∘ s.pos) j, x (s.pos p)) =
      ∑ i, weight blk x v s j i • v i := by
  rw [fibre,sum_filter,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [weight,Finset.sum_smul]
  apply sum_congr rfl
  intro b _
  simp only [comp_apply]
  split <;> simp [s.val]

include hv in
theorem weights_zero (hx : cancels blk x) (j : J)
    (hc : (fibre (blk ∘ s.pos) j).card = (fibre blk j).card) :
    ∀ i, weight blk x v s j i = 0 := by
  have hm := hx j
  rw [← fill blk x v s hv j hc,sum_image (positions x v s hv).injOn,
    weighted] at hm
  exact Fintype.linearIndependent_iff.mp hv _ hm

end TwinRows

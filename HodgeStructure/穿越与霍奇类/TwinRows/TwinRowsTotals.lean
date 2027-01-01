import TwinRowsChoose

namespace TwinRows

open Function Finset
open scoped Classical

variable {I J P H K : Type*} [Field K] [AddCommGroup H] [Module K H]
    (blk : P → J) (x : P → H) (v : I → H)
variable (s : Sample (K := K) v x) (hv : LinearIndependent K v)

variable [Fintype I] [Fintype P]

variable [Fintype J]
omit [Fintype P] in
theorem fibre_count (c : I → J) : (∑ j, (fibre c j).card) = Fintype.card I := by
  rw [← card_univ]
  exact (Finset.card_eq_sum_card_fiberwise (f := c)
    (s := univ) (t := univ) (fun i _ => mem_univ _)).symm

theorem sum_bound {y : Bool → I → P} (hy : success blk x v y K) :
    Fintype.card I ≤ ∑ j, (fibre blk j).card / 2 := by
  rw [← fibre_count (blk ∘ y false)]
  exact Finset.sum_le_sum fun j _ => hy.2.1 false j

include hv s in
theorem coupled (hx : cancels blk x) :
    (∃ y : Bool → I → P, success blk x v y K) ∧
    Fintype.card I ≤ ∑ j, (fibre blk j).card / 2 := by
  obtain ⟨y,hy⟩ := disjoint_choices blk x v s hv hx
  exact ⟨⟨y,hy⟩,sum_bound blk x v hy⟩

end TwinRows

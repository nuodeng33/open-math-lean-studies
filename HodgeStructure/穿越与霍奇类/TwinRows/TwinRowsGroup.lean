import TwinRowsWeight

namespace TwinRows

open Function Finset
open scoped Classical

variable {I J P H K : Type*} [Field K] [AddCommGroup H] [Module K H]
    (blk : P → J) (x : P → H) (v : I → H)
variable (s : Sample (K := K) v x) (hv : LinearIndependent K v)

theorem paired_if_zero {j : J} (i : I) (hz : weight blk x v s j i = 0) :
    blk (s.pos (i,true)) = j ↔ blk (s.pos (i,false)) = j := by
  rw [weight,Fintype.sum_bool] at hz
  by_cases ht : blk (s.pos (i,true)) = j <;>
    by_cases hf : blk (s.pos (i,false)) = j <;>
    simp [ht,hf,s.nz] at hz ⊢

theorem bundled [Fintype I] (j : J) (hz : ∀ i, weight blk x v s j i = 0) :
    fibre (blk ∘ s.pos) j =
      (univ.filter (fun i => blk (s.pos (i,false)) = j)) ×ˢ (univ : Finset Bool) := by
  ext ⟨i,b⟩
  cases b <;> simp [paired_if_zero blk x v s i (hz i)]

end TwinRows

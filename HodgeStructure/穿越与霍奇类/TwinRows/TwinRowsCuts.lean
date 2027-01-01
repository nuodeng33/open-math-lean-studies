import TwinRowsBalance

namespace TwinRows

open Function Finset
open scoped Classical

variable {I J P H K : Type*} [Field K] [AddCommGroup H] [Module K H]
    (blk : P → J) (x : P → H) (v : I → H)
variable (s : Sample (K := K) v x) (hv : LinearIndependent K v)

include hv in
theorem only_slot (i j : I) (b c : K) (hn : b ≠ 0)
    (he : b • v i = c • v j) : i = j := by
  by_contra h
  let f (k : I) := if k = i then b else -c
  have hs : ∑ k ∈ ({i,j} : Finset I), f k • v k = 0 := by
    rw [sum_pair h]
    simp [f,Ne.symm h,he]
  have hn' := (linearIndependent_iff'.mp hv) {i,j} f hs i (by simp)
  exact hn (by simpa [f] using hn')

include hv in
theorem positions : Injective s.pos := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  have hij : i = j :=
    only_slot v hv i j (s.coeff (i,b)) (s.coeff (j,c)) (s.nz _) (by
      rw [← s.val (i,b),← s.val (j,c),h])
  subst j
  cases b <;> cases c
  · rfl
  · exact (s.diff i h.symm).elim
  · exact (s.diff i h).elim
  · rfl

end TwinRows

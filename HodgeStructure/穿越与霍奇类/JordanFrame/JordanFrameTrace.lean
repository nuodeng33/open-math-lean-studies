import JordanFrameHarness

namespace JordanFrame

variable (R : Type*) [CommRing R] {k : ℕ}

theorem bridge_trace (hk : 2≤k) :
    Matrix.trace (graph R (k+1) (rev k) * graph R (k+1) (go k)) = 2 := by
  rw [chain_law R rev_safe,Matrix.trace]
  let z : Fin (k+1) := ⟨0,by omega⟩
  let t : Fin (k+1) := ⟨k,by omega⟩
  have e (i : Fin (k+1)) :
      (graph R (k+1) (rev k ∘ go k)).diag i =
      (if z = i then (1:R) else 0) + (if t = i then (1:R) else 0) := by
    rw [Matrix.diag_apply,entry]
    simp only [Function.comp_apply,rev,go,Fin.ext_iff,z,t]
    by_cases h : i.val=0
    · simp [h,show k≠0 by omega]
    by_cases a : i.val=k
    · simp [a,show k≠0 by omega,show 0≠k by omega,show k-1 ≠ k by omega]
    · simp [a,h,Ne.symm a,Ne.symm h,show k+1≠k-1 by omega,
        show k+1≠i.val by omega]
  simp_rw [e]
  rw [Finset.sum_add_distrib]
  simp [one_add_one_eq_two]

theorem bridge_term (hk : 2≤k) (i : ℕ) :
    (graph R (k+1) (move (k+1) k 1))^i * graph R (k+1) (rev k) *
      (graph R (k+1) (move (k+1) k 1))^(k-i) = 0 := by
  rw [move_power R (by omega),move_power R (by omega),mul_assoc,chain_law R rev_safe,
    chain_law R (move_safe _)]
  apply chain_empty
  intro j hj
  by_cases h : i=0
  · subst i
    simp [move,rev,show k≠0 by omega,show k+1≠k-1 by omega]
  · simp only [Function.comp_apply,move,rev]
    split_ifs <;> omega

end JordanFrame

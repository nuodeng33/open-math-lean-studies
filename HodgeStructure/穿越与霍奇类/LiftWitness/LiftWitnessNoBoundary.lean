import LiftWitnessDetect

namespace LiftWitness

variable {K : Type*} [CommRing K]

def cycleScore (j : ℕ) : ℤ := oneInterleave (2*j) * pairs j

def barSum {L : Type*} [CommRing L] (u : List (L × List Letter)) : L :=
  (u.map (fun z => z.1 * (boundaryScore z.2 : L))).sum

theorem every_sum (u : List (K × List Letter)) : barSum u = 0 := by
  simp [barSum,every_word]

theorem all_lengths [CharZero K] (j : ℕ) (u : List (K × List Letter)) :
    (cycleScore j : K) ≠ barSum u := by
  rw [every_sum,cycleScore,head_count,Int.cast_natCast]
  exact Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'

theorem lower_room (j : ℕ) (a : List ℕ)
    (bound : ∀ i ∈ a, i ≤ 3) (hl : a.length = 2*j) : a.sum < 6*j+1 := by
  have h : a.sum ≤ 3*a.length := by
    clear hl
    induction a with
    | nil => simp
    | cons v a ih =>
      have hv := bound v List.mem_cons_self
      have ht := ih fun i hi => bound i (List.mem_cons_of_mem _ hi)
      rw [List.sum_cons,List.length_cons]
      omega
  omega

end LiftWitness

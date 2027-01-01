import JordanFrameStep

namespace JordanFrame

def go (k i : ℕ) := if i=0 then k else if i=k then k-1 else k+1
def rev (k i : ℕ) := if i=k then 0 else if i=k-1 then k else k+1
def edge (k i : ℕ) := if i=1 then 0 else k

variable (R : Type*) [CommRing R] {k : ℕ}

theorem go_safe : Stays (k+1) (go k) := by
  intro i h
  unfold go
  split_ifs <;> omega

theorem rev_safe : Stays (k+1) (rev k) := by
  intro i h
  unfold rev
  split_ifs <;> omega

theorem edge_safe (hk : 2≤k) : Stays k (edge k) := by
  intro i h
  unfold edge
  split_ifs <;> omega

theorem cube (hk : 2≤k) : graph R (k+1) (go k) ^ 3 = 0 := by
  rw [pow_succ',pow_two,chain_law R go_safe,chain_law R go_safe]
  apply chain_empty
  intro i _
  simp only [Function.comp_apply]
  have h0 : k≠0 := by omega
  have h1 : k-1≠0 := by omega
  have h2 : k-1≠k := by omega
  by_cases hi : i=0
  · simp [go,hi,h0,h1,h2]
  by_cases hj : i=k
  · simp [go,hj,h0,h1,h2]
  simp [go,hi,hj]

theorem commute_base (hk : 2≤k) :
    graph R (k+1) (move (k+1) k 1) * graph R (k+1) (go k) =
       graph R (k+1) (go k) * graph R (k+1) (move (k+1) k 1) := by
  rw [chain_law R go_safe,chain_law R (move_safe _)]
  apply chain_eq
  intro i _
  simp only [Function.comp_apply,move,go]
  split_ifs <;> omega

end JordanFrame

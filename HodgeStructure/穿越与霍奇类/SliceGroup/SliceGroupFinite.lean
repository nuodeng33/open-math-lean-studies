import SliceGroupCost

namespace SliceGroup

def prefixCount (d : ℕ) (f : ℕ → ℕ) (n : ℕ) :=
  ∑ j ∈ Finset.range n, if j ≤ d then f j else 0

theorem difference (d : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    prefixCount d f (n+1) - prefixCount d f n = if n ≤ d then f n else 0 := by
  rw [prefixCount,prefixCount,Finset.sum_range_succ]
  omega

theorem last_rise (d : ℕ) (f : ℕ → ℕ) (hp : ∀ i ≤ d, 0 < f i) (n : ℕ) :
    prefixCount d f n < prefixCount d f (n+1) ↔ n ≤ d := by
  have h := difference d f n
  by_cases hl : n ≤ d
  · have hh := hp n hl
    rw [ite_eq_left hl] at h
    omega
  · rw [ite_eq_right hl] at h
    omega

theorem terminal {m d : ℕ} (hd : d ≤ m) (f : ℕ → ℕ) (he : f d = 1) :
    prefixCount d f (m+1) - prefixCount d f m = if d = m then 1 else 0 := by
  rw [difference]
  by_cases h : d = m
  · subst m
    simp [he]
  · split_ifs <;> omega

theorem terminal_rank {m d r : ℕ} (hd : m = d + r) (f : ℕ → ℕ) (he : f d = 1) :
    prefixCount d f (m+1) - prefixCount d f m = 1 ↔ r = 0 := by
  rw [terminal (by omega) f he]
  split <;> omega

end SliceGroup

import PcChecks

namespace PencilChain
variable {V H J : Type} {K : Type} [Field K] [AddCommGroup V] [Module K V]
variable [AddCommGroup H] [Module K H]
variable {P : ℕ → Module.End K V} {U : ℕ → V →ₗ[K] H}
variable {T : ℕ → H →ₗ[K] V} {R : ℕ → Module.End K V}

variable {keep : ℕ → J → Prop} {F : V →ₗ[K] J → K}
variable {n : ℕ} {j : J} {e : V}

theorem eq_sq (t : Tests P n F keep j e) (z : ∀ i, n < i → P i = 0)
    (i : ℕ) (v : V) : P i (P i v) = P i v := by
  by_cases a : i ≤ n
  · apply t.inj
    funext b
    by_cases h : keep i b
    · exact t.select i a _ _ h
    · rw [t.reject i a _ _ h,t.reject i a _ _ h]
  rw [z i (by omega), LinearMap.zero_apply,LinearMap.zero_apply]

theorem eq_swap (t : Tests P n F keep j e) (z : ∀ i, n < i → P i = 0)
    (i k : ℕ) (v : V) : P i (P k v) = P k (P i v) := by
  by_cases a : i ≤ n
  · by_cases b : k ≤ n
    · apply t.inj
      funext u
      by_cases m : keep i u
      · rw [t.select i a _ _ m]
        by_cases p : keep k u
        · rw [t.select k b _ _ p,t.select k b _ _ p,t.select i a _ _ m]
        rw [t.reject k b _ _ p,t.reject k b _ _ p]
      rw [t.reject i a _ _ m]
      by_cases p : keep k u
      · rw [t.select k b _ _ p,t.reject i a _ _ m]
      rw [t.reject k b _ _ p]
    rw [z k (by omega),LinearMap.zero_apply,LinearMap.zero_apply,map_zero]
  rw [z i (by omega),LinearMap.zero_apply,LinearMap.zero_apply,map_zero]

end PencilChain

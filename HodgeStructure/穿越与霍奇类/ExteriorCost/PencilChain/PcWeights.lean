import PcReach

namespace PencilChain

variable {K H V : Type} [Field K]
variable [AddCommGroup H] [Module K H] [AddCommGroup V] [Module K V]
variable {P : ℕ → Module.End K V} {U : ℕ → V →ₗ[K] H} {D : ℕ → H →ₗ[K] V}

variable {J : Type} {F : V →ₗ[K] J → K}

structure Tests (P : ℕ → Module.End K V) (n : ℕ) (F : V →ₗ[K] J → K)
    (keep : ℕ → J → Prop) (j : J) (e : V) : Prop where
  inj : Function.Injective F
  select : ∀ k ≤ n, ∀ v t, keep k t → F (P k v) t = F v t
  reject : ∀ k ≤ n, ∀ v t, ¬ keep k t → F (P k v) t = 0
  focus : ∀ k ≤ n, keep k j
  sep : ∀ t, t ≠ j → ∃ k ≤ n, ¬ keep k t
  unit : F e j = 1
  rest : ∀ t, t ≠ j → F e t = 0

variable {n : ℕ} {keep : ℕ → J → Prop} {j : J} {e : V}
theorem first (a : Tests P n F keep j e) : Here P 0 n e := by
  intro k _ b
  rw [Nat.zero_add] at b
  apply a.inj
  funext t
  by_cases h : keep k t
  · exact a.select k b e t h
  · rw [a.reject k b e t h, a.rest t (fun p => h (p.symm ▸ a.focus k b))]

theorem unit_ne (a : Tests P n F keep j e) : e ≠ 0 := by
  intro r
  have h := a.unit
  rw [r,map_zero] at h
  exact zero_ne_one h

end PencilChain

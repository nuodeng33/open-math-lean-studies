module

public import LogRank.ParityPrice

/-! The charged bit count eventually exceeds every lower logarithmic power. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ParityGrid

open Finset Grid Signal FourTree LogRank.Positive
variable {n t m q N k u : ℕ} {X Y I : Type}


variable {p v A : ℕ}

theorem fast_side (hp : 2^p < 3^v) (A : ℕ) :
    ∃ n₀, 0 < n₀ ∧ ∀ n ≥ n₀,
      A * height (cap n + 1)^p < (3^n)^v := by
  obtain ⟨m,hm,h⟩ := beats_polynomial (by positivity) hp ((A+1)*40^p) p
  refine ⟨m,hm,fun n hn => ?_⟩
  have hhi := Nat.pow_le_pow_left (cap_height (hm.trans_le hn)) p
  apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self A)
    (by have := height_pos (cap n+1); positivity : 0 < height (cap n + 1)^p))
  apply (Nat.mul_le_mul_left _ hhi).trans
  have hh := h n hn
  rw [← pow_mul (2:ℕ),Nat.mul_comm p n,pow_mul (2:ℕ),
    ← pow_mul (3:ℕ),Nat.mul_comm v n,pow_mul (3:ℕ)] at hh
  rw [Nat.succ_eq_add_one,mul_pow,mul_pow]
  exact (le_of_eq (by ring)).trans hh

theorem side_dominates (hp : 2^p < 3^v) (A : ℕ) :
    ∃ n₀, 0 < n₀ ∧ ∀ n ≥ n₀,
      A * height (cap n + 1)^p < (side n - 2)^v := by
  obtain ⟨m,hm,h⟩ := fast_side hp A
  refine ⟨m,hm,fun n hn => (h n hn).trans_le (Nat.pow_le_pow_left ?_ v)⟩
  have h₁ : 3 ≤ 3^n := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 3) (hm.trans_le hn)
  have h₂ : 3^n*2 ≤ side n := Nat.mul_le_mul_left _ (by omega)
  omega

end LogRank.ParityGrid

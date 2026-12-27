module

public import LogRank.EntropyRank

/-! Robustness under subtracting any matrix of small entropy
charge. The remainder may have either sign and unbounded entries. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open Finset LogRank.Positive
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {W : X → Y → ℝ} {p u : X → ℝ} {q v : Y → ℝ}
    {f : X → Y → Bool} {b : Bool} {H : ℕ}

theorem Restrained.rigidity (e : Restrained f b p q H)
    (hp : Law p) (hq : Law q) (h : ∀ x, 0 < p x) (k : ∀ y, 0 < q y)
    (hi : 0 < interaction (bad f b) p q)
    {A : X → Y → ℝ} {c : ℝ} (ha : Pays p q A c) (hc : c ≤ H) :
    let Z := yes f b - A
    ((H:ℝ)-c)^2 ≤ (Matrix.of Z).rank * expectation (Z * Z) p q := by
  let Z := yes f b - A
  let R := residual (bad f b) p q
  let s := interaction (bad f b) p q
  have hs : 0 < s := hi
  have h₀ : 0 ≤ s*((H:ℝ)-c) := mul_nonneg hs.le (sub_nonneg.mpr hc)
  have hm : s*((H:ℝ)-c) ≤ (H:ℝ)*expectation (Z*R) p q := by
    unfold Z R s
    rw [sub_mul,expect_sub,interaction_eq hp hq]
    linarith only [e.test hp hq h k hi ha]
  have h₁ := (pow_le_pow_left₀ h₀ hm 2).trans (e.proxy_bound hp hq h k hi Z)
  rw [mul_pow,mul_assoc] at h₁
  exact le_of_mul_le_mul_left h₁ (by positivity)

end LogRank.Signal

import SweepPfCoefficients

noncomputable section
namespace SweepPf

variable {K T : Type*} [Field K] [CharZero K] {k : ℕ}

def average (c : Perms k → T → K) : T → K :=
  (Fintype.card (Perms k) : K)⁻¹ • ∑ σ, c σ

theorem mean_power (B : Submodule K (T → K)) (y : T → K)
    (c : Perms k → T → K) (hc : ∀ σ, c σ - y ∈ B) :
    average c - y ∈ B := by
  have hc' : ∑ σ : Perms k, (c σ - y) ∈ B := by
    exact B.sum_mem fun σ _ => hc σ
  have hp : (Fintype.card (Perms k) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hs := B.smul_mem (Fintype.card (Perms k) : K)⁻¹ hc'
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      smul_sub, ← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀ hp, one_smul] at hs
  exact hs

variable {E : Type*} [AddCommGroup E] [Module K E]
  (U : Submodule K E) [Module.Finite K U] (Q : E →ₗ[K] E →ₗ[K] K)

omit [CharZero K] in
theorem average_low (degree : T → ℕ) (c : Perms k → T → K)
    (hcoeff : ∀ x, (fun σ => c σ x) ∈
      Submodule.span K (contributions U Q k (degree x)))
    (x : T) (hx : degree x < 2 * k - Module.finrank K U) :
    average c x = 0 := by
  have h := coefficient_zero U Q _ hx (hcoeff x)
  simp only [average, Pi.smul_apply, Finset.sum_apply, h, smul_zero]

end SweepPf

module

public import LogRank.CanopySelect

/-! Specialize simultaneous concentration at the scale needed for adaptive tensor tests. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Canopy

open Finset Real
open scoped Classical
open Matrix Moment Compression
variable {H J X Y Z : Type} [Fintype H] [Fintype J] [Fintype Z]
    {U V : Finset X} {T W : Finset Y} {K : ℕ} {c R δ L : ℝ}


open LogRankConjecture
variable {f : X → Y → Bool} {x : X → H → ℝ} {y : Y → H → ℝ}

variable {k n d e g p q m : ℕ}

def stake (K : ℕ) : ℝ := (K:ℝ)^204002

def radius (K : ℕ) (c : ℝ) : ℝ := 1 / (4*c^2*(K:ℝ)^4000)

theorem exponent_cost (hk : 16 ≤ (K:ℝ)) :
    2 - stake K * ((1/(K:ℝ)^4000)/16) ≤ -(K:ℝ)^200000 := by
  have hp : 0 < (K:ℝ) := by linarith
  have h₁ : 1 ≤ (K:ℝ)^200000 := one_le_pow₀ (by linarith)
  have h₂ : 16^2 ≤ (K:ℝ)^2 := pow_le_pow_left₀ (by norm_num) hk _
  unfold stake
  rw [show (204002:ℕ) = 200000 + 2 + 4000 by decide,pow_add,pow_add,
    ← mul_div_assoc,mul_assoc _ ((K:ℝ)^4000),
    mul_one_div,div_self (by positivity : (K:ℝ)^4000 ≠ 0),mul_one]
  nlinarith only [h₁,mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (K:ℝ)^200000 by positivity)]

theorem cloud (hk : 16 ≤ K) (hp : 0 < c) (hu : U.Nonempty)
    (hs : ∀ i ∈ U, en (x i) ≤ 1) (h : Dispersed (stake K) c U x) :
    ThinCloud K (radius K c) U x := by
  have hK : 16 ≤ (K:ℝ) := by exact_mod_cast hk
  have hk₀ : 0 < K := by omega
  refine ⟨hu,hs,?_⟩
  intro I _ A hA hm
  have hd : 1 / (K:ℝ)^4000 ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num)
      (le_trans (by linarith : 4 ≤ (K:ℝ)) (le_self_pow₀ (by linarith) (by decide)))
  have ha : 4 * c^2 * Angle.mass A ≤ (1/(K:ℝ)^4000)^2 := by
    apply (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 4*c^2)).trans
    unfold radius
    apply le_of_eq
    field_simp
  have he := (h (by positivity) hd A hA ha).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (exponent_cost hK)) (Nat.cast_nonneg _))
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  simpa only [mul_one_div] using he

end LogRank.Canopy

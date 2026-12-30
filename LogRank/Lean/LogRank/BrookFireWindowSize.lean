module

public import LogRank.BrookFireWindow

/-! The next gradient threshold is covered by the current rotation estimate. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
namespace Fire

variable {I : Type} [Fintype I] {d h n : ℕ}

variable {s S : ℝ} {g : I → ℝ} {k : ℕ}

theorem sector_size (hs : 1 ≤ s) :
    ∃ k : ℕ, 0 < k ∧ (k:ℝ) ≤ (s^2)^16 ∧ (s^16)^2 ≤ 2*k := by
  have h : 1 ≤ (s^2)^16 := one_le_pow₀ (one_le_pow₀ hs)
  let k := ⌊(s^2)^16⌋₊
  have hk : 1 ≤ k := (Nat.le_floor (by exact_mod_cast h : ((1:ℕ):ℝ) ≤ (s^2)^16))
  have ht : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hu : (s^2)^16 < (k:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨k,hk,Nat.floor_le (by positivity),?_⟩
  rw [← pow_mul,Nat.mul_comm 16 2,pow_mul]
  linarith only [ht,hu]

theorem window_reward (hd : 0 < k) (hg : ∀ i, 0 ≤ g i)
    (hs : 1 ≤ s) (hS : 2 ≤ S) (hk : (s^16)^2 ≤ 2*k)
    (d : ℕ) (Y : FieldOf I) :
    let E := sqMean d Y + load d g Y
    let P := ∑ i ∈ active ((s^16)^2) g, sqMean d (part i Y)
    (k:ℝ)⁻¹ * P ≤ 4096*S^2 * E ∧
    2 * (sqMean d Y + (k:ℝ)⁻¹ * P) ≤ 4096*S^2 * E := by
  intro E P
  have hv : 0 ≤ E := add_nonneg (sqMean_nn _) (load_nonnegative hg d Y)
  have hu : sqMean d Y ≤ E := le_add_of_nonneg_right (load_nonnegative hg d Y)
  have hP : 2*P ≤ 4096*((s^16)^2) * E := above_reward hg (one_le_pow₀ hs) d Y
  have hx : (k:ℝ)⁻¹ * P ≤ 4096 * E := by
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith only [hP,mul_le_mul_of_nonneg_right hk hv]
  have hy : 4 ≤ S^2 := by nlinarith only [hS]
  constructor <;> linarith only [hx,hu,hv,mul_le_mul_of_nonneg_right hy hv]

end Fire
end LogRank.Square.Fast.Brook

module

public import LogRank.VirgaCover

/-! Convert Gram eigenvalues to actual Fock scores, charging the measurement bound once for all orders. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Virga

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook Square.Fast.Sobolev
open Iris Mica
variable {Z I T : Type} [Fintype Z] [Fintype I] [Fintype T] {d h k K s n N N₀ j m l : ℕ}
    {u g : Coef Z h} {P : Op Z h} {A B : Matrix (Key Z h) I ℝ}
    {a b ρ ε δ t α μ η ξ κ₀ κ₁ : ℝ} {times : T → ℝ}
    {old F : T → Op Z h} {z : Fin n → Ray u N₀ j}

variable {U V : Op Z h} {D : ℝ}

theorem packet_price (A : Op Z h)
    (he : ∀ i, 1 ≤ i → i ≤ h →
      α^(2*i) * Mica.energy A (read (letter 1) g i) ≤ D) (hd : 0 ≤ D) :
    Mica.score h 0 (physicalPacket (√(h:ℝ)*α) g) A ≤ exp h * D := by
  have h₀ : ∑ n ∈ range h, (h:ℝ)^(n+1) / ((n+1).factorial:ℝ) ≤ exp h := by
    apply le_trans _ (sum_le_exp_of_nonneg (by positivity) (h+1))
    rw [Finset.sum_range_succ']
    exact le_add_of_nonneg_right (by positivity)
  rw [Mica.score,zero_add]
  apply le_trans _ (mul_le_mul_of_nonneg_right h₀ hd)
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [div_mul_eq_mul_div,physicalPacket,energy_scaled,← pow_mul,Nat.mul_comm (i+1) 2,
    pow_mul _ 2,mul_pow,sq_sqrt (by positivity),mul_pow,← pow_mul α,mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (he _ (by omega) (mem_range.mp hi)) (by positivity)) (by positivity)

theorem pair_gram (U V : Op Z h) (g : Coef Z h) (n : ℕ) :
    Mica.energy (U*Uᵀ+V*Vᵀ) (read (letter 1) g n) =
      en (read (fromCols (letter U) (letter V)) g n) := by
  have ht : tensorRead (pair₁ g) (letterWord (1 : Op Z h)) n =
      read (letter 1) g n := by
    apply tensorRead_pair₁
    exact fun i => coeff₁_letterWord _ i
  have hc := gram (pair₁ g) (letterWord 1) (fromCols U V) n
  have hz := raw_read g U V (fun _ => 1) n
  rw [tint_one,diagonal_one,Matrix.mul_one] at hz
  have hm : fromCols U V * (fromCols U V)ᵀ = U*Uᵀ+V*Vᵀ := by
    ext i j
    simp [Matrix.mul_apply,Fintype.sum_sum_type]
  rw [cols_letters,hz,ht,hm] at hc
  exact hc.symm

theorem double_packet (U V : Op Z h) (hu : center Z h * U = U)
    (hv : center Z h * V = V)
    (he : ∀ i, 1 ≤ i → i ≤ h → α^(2*i) *
      en (read (fromCols (down Z h * U) (down Z h * V)) g i) ≤ D) (hd : 0 ≤ D) :
    Mica.score h 0 (physicalPacket (√(h:ℝ)*α) g) (U*Uᵀ+V*Vᵀ) ≤ exp h * D := by
  apply packet_price _ _ hd
  intro i hi hh
  rw [pair_gram,letter_eq,letter_eq,Matrix.mul_assoc,hu,Matrix.mul_assoc,hv]
  exact he i hi hh

end LogRank.Virga

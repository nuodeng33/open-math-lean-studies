module

public import LogRank.SquareAdvance

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression

variable {X I L Z : Type} [Fintype Z] [Fintype I] [Fintype L]
    {d s : ℕ} {t c : ℝ}

def nextResidual (z : X → Z → ℝ) (R : X → Op Z d) (S : ℝ) (x : X)
    (p : Matrix (Key Z d) I ℝ) :=
  ((2:ℝ)^d)⁻¹ • (J Z d * spread p - E (d := d) (widen z R S) x * (J Z d * spread p))

omit [Fintype I] in
theorem nextResidual_zero (z : X → Z → ℝ) (R : X → Op Z d) (S : ℝ) (x : X)
    (p : Matrix (Key Z d) I ℝ) :
    E (d := d) (widen z R S) x * nextResidual z R S x p = 0 := by
  rw [nextResidual,Matrix.mul_smul,advance_zero,smul_zero]

theorem nextResidual_mass (z : X → Z → ℝ) (R : X → Op Z d) (S : ℝ) (x : X)
    (p : Matrix (Key Z d) I ℝ) :
    Angle.mass (nextResidual z R S x p) ≤ Angle.mass p := by
  let C := J Z d * spread p - E (d := d) (widen z R S) x * (J Z d * spread p)
  have he : Angle.mass (nextResidual z R S x p) = ((2:ℝ)^d)⁻¹^2 * Angle.mass C := by
    rw [nextResidual,mass_cols,mass_cols,mul_sum]
    exact sum_congr rfl fun i _ => en_factor _ (C.col i)
  have ht : ((2:ℝ)^d)^2 = 4^d := by rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num
  rw [he,inv_pow,ht,inv_mul_le_iff₀ (by positivity)]
  exact advance_mass _ _ _ _ _

theorem advance_scaled (z : X → Z → ℝ) (R : X → Op Z d) (S : ℝ) (x : X)
    (p : Matrix (Key Z d) I ℝ) (H : Matrix (Key (W Z d) d) L ℝ)
    (hc : Moment.Contractive H) (hpos : ∀ i, H.col i ∈ positive (widen z R S) x)
    (hop : Moment.opLE (F (d := d) z x * spun (B z R S x * spread p)) ((2:ℝ)^d / t))
    (hn : measure H (nextResidual z R S x p) s ≤ c * Angle.mass H) :
    measure H (J Z d * p) (s+1) ≤
      2 * 4^d * (c + slotPrice d s / t^2) * Angle.mass H := by
  have ht : ((2:ℝ)^d)^2 = 4^d := by rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num
  rw [nextResidual,measure_smul,inv_pow,ht,inv_mul_le_iff₀ (by positivity)] at hn
  rw [← measure_old]
  apply (advance_price z R S x p H hc hpos s hop).trans
  exact (mul_le_mul_of_nonneg_left (add_le_add hn le_rfl) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by rw [div_pow,ht]; simp only [div_eq_mul_inv]; ring)

end LogRank.Square

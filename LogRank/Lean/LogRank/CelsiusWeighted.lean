module

public import LogRank.CelsiusGram

/-! Weighted squared Gram entries on arbitrary finite families of fields. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Celsius

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook

variable {I J : Type} [Fintype I] [Fintype J] {d k m n : ℕ}
    {F G : FieldOf I} {a b g : I → ℝ} {ρ : ℝ}

def energy (d : ℕ) (w : J → ℝ) (X : J → FieldOf I) :=
  ∑ i, w i * ∑ j, w j * (bracket d (X i) (X j))^2

theorem energy_sqrt (d : ℕ) {w : J → ℝ} (hw : ∀ i, 0 ≤ w i) (X : J → FieldOf I) :
    energy d w X =
      ∑ i, ∑ j, (bracket d ((√(w i):ℂ) • X i) ((√(w j):ℂ) • X j))^2 := by
  simp only [energy,mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    rw [bracket_smul_left,bracket_smul_right,mul_pow,mul_pow,sq_sqrt (hw i),sq_sqrt (hw j)]

theorem energy_gain {w : J → ℝ} (hw : ∀ i, 0 ≤ w i) {X : J → FieldOf I}
    (hx : ∀ j, Within k (X j)) (hk : k ≤ d) (ha : ∀ i, 1 ≤ a i) :
    energy d w X ≤ energy d w (fun j => tintField a (X j)) := by
  let Y (j) := (√(w j):ℂ) • X j
  have hy (j) : Within k (Y j) := (hx j).smul _
  rw [energy_sqrt d hw,energy_sqrt d hw]
  simpa only [Y,tint_smul] using gram_sum hy hk ha

theorem energy_scale {w v : J → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hr : 0 ≤ ρ) (hv : ∀ i, ρ * w i ≤ v i) (d : ℕ) (X : J → FieldOf I) :
    ρ^2 * energy d w X ≤ energy d v X := by
  simp only [energy,mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have h := mul_le_mul (hv i) (hv j) (mul_nonneg hr (hw j)) ((mul_nonneg hr (hw i)).trans (hv i))
  rw [← mul_assoc (v i)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (sq_nonneg _))
  exact le_of_eq (by ring)

theorem energy_family {L : Type} [Fintype L] (d : ℕ) (w : L → ℝ)
    (X : J → L → FieldOf I) :
    energy d (fun p : J × L => w p.2) (fun p => X p.1 p.2) =
      ∑ j, ∑ l, ∑ p, w p * ∑ q, w q * (bracket d (X j p) (X l q))^2 := by
  simp only [energy,Fintype.sum_prod_type,mul_sum]
  exact sum_congr rfl fun _ _ => sum_comm

end LogRank.Celsius

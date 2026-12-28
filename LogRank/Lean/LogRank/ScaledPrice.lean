module

public import LogRank.ScaledRead

/-! A single rescaling pays the full cost of every read up to the desired order. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Rounds

open Finset Matrix Real Filter
variable {I X Y Z L : Type} {b n k d t m c r j : ℕ}

open Jet Compression
open scoped Classical
variable {V V' : Type} [Fintype Z] [Fintype I] [Fintype V] [Fintype V']
    {z : X → Z → ℝ} {z' : X → V → ℝ} {z'' : X → V' → ℝ}
    {T U : X → Finset Y}

open Square


variable {D : ℝ}

theorem attenuated_en (hc : 1 ≤ D) (s : ℕ) (hs : (s:ℝ) ≤ D)
    (f : Key Z d → ℝ) : en (dilate s (damp Z d D *ᵥ f)) ≤ en f := by
  rw [en_sum,en_sum]
  have hp : 0 < D := zero_lt_one.trans_le hc
  apply sum_le_sum
  intro w _
  have h : ((s:ℝ)/D)^w.val.length ≤ 1 :=
    pow_le_one₀ (by positivity) ((div_le_one hp).mpr hs)
  have hv : dilate s (damp Z d D *ᵥ f) w = ((s:ℝ)/D)^w.val.length * f w := by
    rw [dilate,damp_apply,div_pow,div_eq_mul_inv,mul_assoc]
  rw [hv,mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (by positivity) h)

theorem scale_price [Fintype L] (hc : 1 ≤ D) (s : ℕ) (hs : (s:ℝ) ≤ D)
    (H : Matrix (Key Z d) L ℝ) (hc' : Moment.Contractive H)
    (P : Matrix (Key Z d) I ℝ) :
    measure (damp Z d D * H) P s ≤ Angle.mass P := by
  rw [scale_measure,Square.measure,Square.mass_cols]
  exact sum_le_sum fun i _ => (read_grade hc' _ _).trans (attenuated_en hc s hs (P.col i))

end LogRank.Rounds

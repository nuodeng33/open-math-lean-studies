module

public import LogRank.SquareSlotSensitivity

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression

open scoped Classical

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {A : Matrix I J ℝ} {B : Matrix J K ℝ} {u : ℝ}

theorem mass_cols (A : Matrix I J ℝ) : Angle.mass A = ∑ j, en (A.col j) := by
  rw [Angle.mass_sum,sum_comm]
  simp only [en_sum]
  rfl

theorem Cost.frobenius (h : Cost A u) (B : Matrix J K ℝ) :
    Angle.mass (A * B) ≤ u * Angle.mass B := by
  rw [mass_cols,mass_cols,mul_sum]
  exact sum_le_sum fun j _ => h (B.col j)

theorem Cost.right_mul (h : Cost B u) (hu : 0 ≤ u) (A : Matrix I J ℝ) :
    Angle.mass (A * B) ≤ u * Angle.mass A := by
  rw [← Angle.mass_trans,transpose_mul,← Angle.mass_trans A]
  exact (h.transp hu).frobenius Aᵀ

theorem mass_cost (A : Matrix I J ℝ) : Cost A (Angle.mass A) := by
  intro v
  rw [en_sum,Angle.mass_sum,sum_mul]
  refine sum_le_sum fun i _ => ?_
  have hh : ((A *ᵥ v) i)^2 ≤ en (A i) * en v := Angle.cs (A i) v
  rwa [en_sum (A i)] at hh

variable {Z : Type} [Fintype Z] {d : ℕ} {v : Key Z d → ℝ}
    {H P : Op Z d} {t e : ℝ}

theorem hankel_mass (v : Key Z d → ℝ) :
    Angle.mass (hankel v) ≤ (d+1) * en v := by
  have ht : en ((merge Z d)ᵀ *ᵥ v) ≤ (d+1)*en v := merge_transpose_bound _
  apply le_trans _ ht
  rw [Angle.mass_sum,en_sum,Fintype.sum_prod_type]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  simp only [hankel,of_apply]
  split_ifs
  · rw [zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  exact le_rfl

theorem projected_short (p : Moment.Contractive P) (h : Moment.Contractive H) :
    Moment.Contractive (P*H) := by
  intro x
  rw [Moment.test,← mulVec_mulVec]
  exact (p _).trans (h x)

theorem Probe.mass (h : Probe v t H) (hv : en v ≤ 1) :
    Angle.mass H ≤ t^2 * (d+1) := by
  obtain ⟨B,he,hb⟩ := h.factor
  rw [← he]
  exact (hb.right_mul (sq_nonneg t) _).trans
    (mul_le_mul_of_nonneg_left
      ((hankel_mass v).trans (mul_le_of_le_one_right (by positivity) hv))
      (sq_nonneg _))

theorem Probe.projected_cost (h : Probe v t H) (hp : Cost (hankel v - P * hankel v) (e^2)) :
    Cost (H - P * H) (e^2 * t^2) := by
  obtain ⟨B,rfl,hb⟩ := h.factor
  rw [← Matrix.mul_assoc,← Matrix.sub_mul]
  exact hp.comp hb (sq_nonneg _)

end LogRank.Square

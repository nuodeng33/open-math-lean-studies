module

public import StructureCompetition.PencilSelection.SerialForm
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Exact power-series coefficients of the Laurent quotient

PAIR-OBSTRUCTION.md §§2–3. Reflect at the specified degrees and
use the inverse in the power series ring. Upper and lower targets
are monic; the lower reflected series has constant coefficient one.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

abbrev HeadSeries := PowerSeries ℝ

def headSeries (d : ℕ) (p : ℝ[X]) : HeadSeries := (p.reflect d : PowerSeries ℝ)

def headQuot (f g : ℝ[X]) : HeadSeries := headSeries 24 f * (headSeries 20 g)⁻¹

def ratioAt (f g : ℝ[X]) (n : ℕ) := PowerSeries.coeff n (headQuot f g)

variable {f g p q : ℝ[X]} {a b n : ℕ}

theorem head_coeff (d : ℕ) (p : ℝ[X]) (n : ℕ) :
    PowerSeries.coeff n (headSeries d p) = p.coeff (revAt d n) := by
  rw [headSeries,Polynomial.coeff_coe,coeff_reflect]

theorem head_add (d : ℕ) (p q : ℝ[X]) :
    headSeries d (p+q) = headSeries d p + headSeries d q := by
  rw [headSeries,reflect_add,Polynomial.coe_add]
  rfl

theorem head_sub (d : ℕ) (p q : ℝ[X]) :
    headSeries d (p-q) = headSeries d p - headSeries d q := by
  rw [headSeries,reflect_sub,Polynomial.coe_sub]
  rfl

theorem head_scale (d : ℕ) (p : ℝ[X]) (c : ℝ) :
    headSeries d (C c*p) = PowerSeries.C c * headSeries d p := by
  rw [headSeries,reflect_C_mul,Polynomial.coe_mul,Polynomial.coe_C]
  rfl

theorem head_mul (hp : p.natDegree ≤ a) (hq : q.natDegree ≤ b) :
    headSeries (a+b) (p*q) = headSeries a p * headSeries b q := by
  rw [headSeries,reflect_mul _ _ hp hq,Polynomial.coe_mul]
  rfl

theorem head_raise (hp : p.natDegree ≤ a) (b : ℕ) :
    headSeries (a+b) p = PowerSeries.X^b * headSeries a p := by
  have h := head_mul hp (show (1:ℝ[X]).natDegree ≤ b by simp)
  have hu : headSeries b 1 = PowerSeries.X^b := by
    rw [headSeries,reflect_one,Polynomial.coe_pow,Polynomial.coe_X]
  rw [mul_one,hu,mul_comm] at h
  exact h

theorem head_constant (h : p.coeff a = 1) : PowerSeries.constantCoeff (headSeries a p) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,head_coeff,revAt_zero,h]

theorem StandardPair.topF (h : StandardPair f g) : f.coeff 24 = 1 :=
  h.deg1 ▸ h.first.coeff_natDegree

theorem StandardPair.topG (h : StandardPair f g) : g.coeff 20 = 1 :=
  h.deg2 ▸ h.second.coeff_natDegree

theorem StandardPair.cancel (h : StandardPair f g) :
    headQuot f g * headSeries 20 g = headSeries 24 f := by
  rw [headQuot,mul_assoc,PowerSeries.inv_mul_cancel _
    ((head_constant h.topG).trans_ne one_ne_zero),mul_one]

theorem series_product (n : ℕ) (u v : HeadSeries) :
    PowerSeries.coeff n (u*v) =
      ∑ i ∈ Finset.range (n+1), PowerSeries.coeff i u * PowerSeries.coeff (n-i) v := by
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem StandardPair.recur (h : StandardPair f g) (n : ℕ) :
    ratioAt f g n = f.coeff (revAt 24 n) -
      ∑ i ∈ Finset.range n, ratioAt f g i * g.coeff (revAt 20 (n-i)) := by
  have he := congrArg (PowerSeries.coeff n) h.cancel
  rw [series_product,Finset.sum_range_succ,tsub_self,head_coeff,revAt_zero,h.topG,mul_one,
    head_coeff] at he
  simp only [head_coeff] at he
  exact eq_sub_of_add_eq' he

theorem StandardPair.ratio0 (h : StandardPair f g) : ratioAt f g 0 = 1 := by
  rw [h.recur,revAt_zero,Finset.sum_range_zero,sub_zero,h.topF]

end
end StructureCompetition.PencilSelection

module

public import RankCompetition.TR05.HigherRows
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
The third derivative of a polynomial as the limit of a combination of
the values and first derivatives at two nearby points.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Confluence

open Polynomial

def difference (f g : ℝ → ℝ) (t : ℝ) : ℝ :=
  (6 / t^3) * (t * (g t + g 0) - 2 * (f t - f 0))

def defect (p : Polynomial ℝ) : ℝ → ℝ :=
  difference (fun t => p.eval t) (fun t => p.derivative.eval t)

theorem defect_add (p q : Polynomial ℝ) (t : ℝ) :
    defect (p+q) t = defect p t + defect q t := by
  simp only [defect,difference,map_add,eval_add]
  ring

theorem defect_high (a : ℝ) (n : ℕ) {t : ℝ} (ht : t ≠ 0) :
    defect (C a * X^(n+3)) t = 6 * a * (n+1 : ℝ) * t^n := by
  simp only [defect,difference,derivative_C_mul_X_pow,eval_mul,eval_C,eval_pow,eval_X,
    show n+3-1 = n+2 by omega,Nat.cast_add,Nat.cast_ofNat,zero_pow (by omega : n+3 ≠ 0),
    zero_pow (by omega : n+2 ≠ 0)]
  field_simp
  ring

set_option maxHeartbeats 500000 in
theorem defect_limit (p : Polynomial ℝ) :
    Tendsto (defect p) (𝓝[≠] 0) (𝓝 (p.derivative.derivative.derivative.eval 0)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add,eval_add]
    exact (hp.add hq).congr fun t => (defect_add _ _ t).symm
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    rcases n with _ | (_ | (_ | n))
    · refine tendsto_const_nhds.congr fun t => ?_
      simp [defect,difference]
    · simp only [derivative_C_mul_X_pow,eval_mul,eval_C,eval_pow,eval_X]
      refine tendsto_const_nhds.congr fun t => ?_
      norm_num [defect,difference]
      right
      ring
    · simp only [derivative_C_mul_X_pow,eval_mul,eval_C,eval_pow,eval_X]
      refine tendsto_const_nhds.congr fun t => ?_
      norm_num [defect,difference,derivative_C_mul_X_pow]
      right
      ring
    · change Tendsto (defect (C a * X^(n+3))) _ _
      have h : Tendsto (fun t : ℝ => 6*a*(n+1 : ℝ)*t^n) (𝓝[≠] 0)
          (𝓝 (6*a*(n+1 : ℝ)*(0:ℝ)^n)) :=
        tendsto_nhdsWithin_of_tendsto_nhds
          ((continuous_const.mul (continuous_id.pow n)).tendsto 0)
      have he : (C a * X^(n+3)).derivative.derivative.derivative.eval 0 =
          6*a*(n+1 : ℝ)*(0:ℝ)^n := by
        cases n <;> simp only [derivative_C_mul_X_pow,Nat.succ_sub_one,eval_mul,eval_C,
          eval_pow,eval_X] <;> norm_num
        ring
      rw [he]
      exact h.congr' (eventually_mem_nhdsWithin.mono fun t ht => (defect_high a n ht).symm)

end RankCompetition.TR05.Confluence

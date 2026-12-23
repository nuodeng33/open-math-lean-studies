module

public import StructureCompetition.BinaryForms.CurvatureBudget

/-! Exact rational separation on both subintervals excludes all interior dominant modes at the cutoff. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d k : ℕ} {A : ℕ → ℂ} {P : ℝ[X]} {S : Finset ℝ} {b t : ℝ}

theorem curvature_small (d : ℕ) (hl : (1/48:ℝ)≤t) (hr : t≤1/4) :
    (-log t+log 4)*(47*d/10^6) ≤ (-log t)*(9*d*t^2/32) := by
  have hp : 0<t := by linarith only [hl]
  have hh := Real.log_le_log hp hr
  rw [one_div,Real.log_inv] at hh
  have hv : 0≤ -log t := neg_nonneg.mpr
    (Real.log_nonpos hp.le (by linarith only [hr]))
  have ha : -log t+log 4≤2*(-log t) := by linarith only [hh]
  refine (mul_le_mul_of_nonneg_right ha (by positivity : 0≤47*d/(10:ℝ)^6)).trans ?_
  rw [mul_comm (2:ℝ),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hv
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hl 2)
    (Nat.cast_nonneg d : 0≤(d:ℝ)),Nat.cast_nonneg d (α := ℝ)]

theorem curvature_large (d : ℕ) (hl : (1/4:ℝ)≤t) (hr : t≤99/100) :
    (-log t+log 4)*(47*d/10^6) ≤ (-log t)*(9*d*t^2/32) := by
  have hp : 0<t := by linarith only [hl]
  have hh := Real.log_le_sub_one_of_pos hp
  have hv : 0≤ -log t := by linarith only [hh,hr]
  have ha : -log t+log 4≤140*(-log t) := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    push_cast
    linarith only [hh,hr,Real.log_two_lt_d9]
  refine (mul_le_mul_of_nonneg_right ha (by positivity : 0≤47*d/(10:ℝ)^6)).trans ?_
  rw [mul_comm (140:ℝ),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hv
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hl 2)
    (Nat.cast_nonneg d : 0≤(d:ℝ)),Nat.cast_nonneg d (α := ℝ)]

theorem Dominant.interior_excluded (g : Dominant d A k) (ha : FourierData d P A)
    (h : CriticalFrame d P b S) (hd : 10^6≤d) (hb : Balanced d P) :
    relativeMode d k∉Icc (1/48:ℝ) (99/100) := by
  intro ht
  have hh := g.curvature_explicit ha h hd hb rfl ht
  rcases le_total (relativeMode d k) (1/4) with hl|hl
  · exact hh.not_ge (curvature_small d ht.1 hl)
  exact hh.not_ge (curvature_large d hl ht.2)

end
end StructureCompetition.BinaryForms

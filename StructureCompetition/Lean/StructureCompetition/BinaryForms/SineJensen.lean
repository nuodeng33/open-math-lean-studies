module

public import StructureCompetition.BinaryForms.Interlacing
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Analysis.Convex.Jensen

/-! Mean sine controls the geometric mean of the doubled sine factors, row by row. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {m : ℕ} {α ξ : Fin m → ℝ} {b : ℝ}

theorem doubled_sine_mean [NeZero m] (x : Fin m → ℝ) (hx : ∀ i, x i∈Ioo 0 π) :
    ∏ i, 2*|sin (x i)| ≤ (2*|sin ((∑ i, x i)/m)|)^m := by
  have hm : 0<(m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hw : (∑ _i : Fin m, (m:ℝ)⁻¹)=1 := by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_inv_cancel₀ hm.ne']
  have h := ConcaveOn.le_map_sum (p := x) (StrictConcaveOn.concaveOn strictConcaveOn_sin_Icc)
    (fun _ _ => (inv_pos.mpr hm).le) hw (fun i _ => Ioo_subset_Icc_self (hx i))
  simp only [smul_eq_mul,←div_eq_inv_mul,←Finset.sum_div] at h
  have hb := finite_amgm (Finset.univ_nonempty (α := Fin m))
    (fun i => 2*|sin (x i)|) (fun _ _ => by positivity)
  rw [Finset.card_univ,Fintype.card_fin] at hb
  refine hb.trans (pow_le_pow_left₀ (by positivity) ?_ m)
  have hz (i : Fin m) := abs_of_pos (sin_pos_of_pos_of_lt_pi (hx i).1 (hx i).2)
  simp only [hz,←Finset.mul_sum,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (h.trans (le_abs_self _)) (by norm_num)

theorem Interlaced.row [NeZero m] (h : Interlaced b α ξ) (k : Fin m) :
    ∏ i, 2*|sin (ξ i-α (i-k))| ≤ (2*|sin (arcMean α ξ+k.val*step m)|)^m := by
  have hh := doubled_sine_mean (fun i => arcDifference α ξ i k) (fun i => h.difference i k)
  simpa only [difference_mean,difference_sin] using hh

end
end StructureCompetition.BinaryForms

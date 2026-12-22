module

public import MatrixCertificates.MultiplicationThirtyCertified

/-! Exact real inequalities from the degree-30 manuscript, section "Exact
local coverage". The tighter bounds below also imply the coarser historical
certificate. All integer inequalities are kernel-checked. -/

@[expose] public section

namespace MultiplicationBudget.Degree30.Paper
open MatrixCertificates.Dyadic
noncomputable section

def preconditioner : RM 31 := fun i j => (rnum i j : ℝ) / (scale : ℝ)

def update (y x : Vec) : Vec := x - lin preconditioner (system x - y)

private def residual (i : Fin 31) : I := fc i + -(if i = 30 then 1 else 0)

private theorem row (i : Fin 31) :
    rowBound (errI ri ji i) ≤ 150535536026752455641 ∧
    rowBound (ri i) ≤ 167016826351374710297591808 ∧
    (dotI (ri i) residual).bound ≤ 3066595643 := by
  fin_cases i
  · exact Checks.manuscript_row0
  · exact Checks.manuscript_row1
  · exact Checks.manuscript_row2
  · exact Checks.manuscript_row3
  · exact Checks.manuscript_row4
  · exact Checks.manuscript_row5
  · exact Checks.manuscript_row6
  · exact Checks.manuscript_row7
  · exact Checks.manuscript_row8
  · exact Checks.manuscript_row9
  · exact Checks.manuscript_row10
  · exact Checks.manuscript_row11
  · exact Checks.manuscript_row12
  · exact Checks.manuscript_row13
  · exact Checks.manuscript_row14
  · exact Checks.manuscript_row15
  · exact Checks.manuscript_row16
  · exact Checks.manuscript_row17
  · exact Checks.manuscript_row18
  · exact Checks.manuscript_row19
  · exact Checks.manuscript_row20
  · exact Checks.manuscript_row21
  · exact Checks.manuscript_row22
  · exact Checks.manuscript_row23
  · exact Checks.manuscript_row24
  · exact Checks.manuscript_row25
  · exact Checks.manuscript_row26
  · exact Checks.manuscript_row27
  · exact Checks.manuscript_row28
  · exact Checks.manuscript_row29
  · exact Checks.manuscript_row30

private theorem matrix_mem (i j : Fin 31) :
    (ri i j).Mem (preconditioner i j) := I.mem_point _

private theorem residual_mem (i : Fin 31) :
    (residual i).Mem (system 0 i - target i) := by
  have h := system_center i
  rw [Checks.center] at h
  by_cases hi : i = 30
  · simpa only [residual, target, hi, ite_true, sub_eq_add_neg] using h.add I.mem_one.neg
  · simpa only [residual, target, ite_eq_right hi, sub_eq_add_neg] using h.add I.mem_zero.neg

private theorem secants (i : Fin 31) :
    Covers cube (⟨(chart inputJet i).val, ji i⟩ : Jet 31) (fun w => system w i) := by
  rw [← Checks.jac]
  exact system_cover i

private theorem scaled_slope (i : Fin 31) :
    (rowBound (errI ri ji i) : ℝ) / scale ≤ 150535536026752455641 / (2 : ℝ)^80 := by
  have h : (rowBound (errI ri ji i) : ℝ) ≤ 150535536026752455641 := by
    exact_mod_cast (row i).1
  simpa only [scale, Int.cast_pow, Int.cast_ofNat] using div_le_div_of_nonneg_right h I.scale_pos.le

/-- Nonsingularity follows from the secant bound on the real box. -/
theorem injective_preconditioner : Function.Injective (lin preconditioner) := by
  choose S hs _ using fun i => (secants i).secant 0 cube_zero 0 cube_zero
  exact injective_of_error (S := show RM 31 from S) matrix_mem hs
    (by norm_num : 150535536026752455641 / (2 : ℝ)^80 < 1) (by norm_num) scaled_slope

/-- The preconditioned residual at the center for the monomial target. -/
theorem center_error :
    ‖lin preconditioner (system 0 - target)‖ ≤ 3066595643 / (2 : ℝ)^80 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : 0 ≤ 3066595643 / (2 : ℝ)^80)).mpr
  intro i
  rw [Real.norm_eq_abs, lin_apply]
  have h : ((dotI (ri i) residual).bound : ℝ) ≤ 3066595643 := by exact_mod_cast (row i).2.2
  apply (dot_mem (matrix_mem i) residual_mem).abs_le.trans
  simpa only [scale, Int.cast_pow, Int.cast_ofNat] using div_le_div_of_nonneg_right h I.scale_pos.le

/-- The target cancels in the difference, so it can be arbitrary. -/
theorem contraction (y x z : Vec) (hx : x ∈ cube) (hz : z ∈ cube) :
    dist (update y x) (update y z) ≤ 150535536026752455641 / (2 : ℝ)^80 * dist x z := by
  apply (dist_pi_le_iff (mul_nonneg (by norm_num) dist_nonneg)).mpr
  intro i
  rw [Real.dist_eq]
  exact (change_bound matrix_mem secants x z y hx hz i).trans
    (mul_le_mul_of_nonneg_right (scaled_slope i) dist_nonneg)

private theorem perturbed_center (y : Vec) (hy : ∀ i, |target i - y i| ≤ eta) :
    ‖update y 0‖ ≤ 3066595643 / (2 : ℝ)^80 + 167016826351374710297591808 / (2 : ℝ)^80 * eta := by
  have he : 0 ≤ eta := by norm_num [eta, etaRaw, scale]
  rw [update, zero_sub, norm_neg]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs]
  apply (center_bound matrix_mem (system 0) target y residual_mem hy he i).trans
  have hc : ((dotI (ri i) residual).bound : ℝ) ≤ 3066595643 := by exact_mod_cast (row i).2.2
  have hr : (rowBound (ri i) : ℝ) ≤ 167016826351374710297591808 := by exact_mod_cast (row i).2.1
  simpa only [scale, Int.cast_pow, Int.cast_ofNat] using
    add_le_add (div_le_div_of_nonneg_right hc I.scale_pos.le)
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hr I.scale_pos.le) he)

/-- Uniform displacement bound, with no rounding of a real input or output. -/
theorem displacement (y x : Vec) (hy : ∀ i, |target i - y i| ≤ eta) (hx : x ∈ cube) :
    ‖update y x‖ ≤ 75482991212 / (2 : ℝ)^80 := by
  have hr : 0 ≤ radius := by norm_num [radius, radiusRaw, scale]
  have dx : dist x 0 ≤ radius := by
    rw [dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg hr).mpr
    intro i
    rw [Real.norm_eq_abs]
    exact hx i
  calc
    _ ≤ dist (update y x) (update y 0) + ‖update y 0‖ := by
      simpa only [dist_zero_right] using dist_triangle (update y x) (update y 0) 0
    _ ≤ 150535536026752455641 / (2 : ℝ)^80 * radius +
        (3066595643 / (2 : ℝ)^80 + 167016826351374710297591808 / (2 : ℝ)^80 * eta) :=
      add_le_add ((contraction y x 0 hx cube_zero).trans
        (mul_le_mul_of_nonneg_left dx (by norm_num))) (perturbed_center y hy)
    _ ≤ _ := by norm_num [radius, radiusRaw, eta, etaRaw, scale]

/-- Keep the actual displacement as a witness, including both closed boundaries. -/
theorem solution (y : Vec) (hy : ∀ i, |target i - y i| ≤ eta) :
    ∃ x : Vec, ‖x‖ ≤ radius ∧ system x = y := by
  have u : {x : Vec | ‖x‖ ≤ radius} = cube := by
    ext x
    change ‖x‖ ≤ radius ↔ ∀ i, |x i| ≤ radius
    have hr : 0 ≤ radius := by norm_num [radius, radiusRaw, scale]
    simpa only [Real.norm_eq_abs] using pi_norm_le_iff_of_nonneg (x := x) hr
  apply roots_of_raw system target (fun i => (chart inputJet i).val) residual ri ji preconditioner
    radiusRaw etaRaw 3066595643 167016826351374710297591808 150535536026752455641
    (by norm_num [radiusRaw]) (by norm_num [etaRaw]) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [scale]) (by norm_num [scale, radiusRaw, etaRaw])
    matrix_mem _ residual_mem (fun i => (row i).1) (fun i => (row i).2.2)
      (fun i => (row i).2.1) y hy
  intro i
  rw [show {x : Vec | ‖x‖ ≤ (radiusRaw : ℝ) / scale} = cube from u]
  exact secants i

end
end MultiplicationBudget.Degree30.Paper

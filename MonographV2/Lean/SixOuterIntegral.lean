import SixMomentPieces
open Set MeasureTheory
open scoped BigOperators ENNReal
namespace ChapterSixVolume
noncomputable section

def outerUpper (j : Fin 11) (x : ℝ) : ℝ :=
  x^(activeSum j+2)*(1/x^(j.val+3))^(j.val+4)/(j.val+4)

def outerLower (j : Fin 11) (x : ℝ) : ℝ :=
  if j.val=10 then 0 else
    x^(activeSum j+2)*(1/x^(j.val+4))^(j.val+4)/(j.val+4)

theorem inversePowerIntegrable (e k n : ℕ) (h : (e:ℝ)+2-(k:ℝ)*(n:ℝ) < -1) :
    IntegrableOn (fun x : ℝ => x^(e+2)*(1/x^k)^n) (Ioi (1:ℝ)) := by
  apply (integrableOn_Ioi_rpow_of_lt h zero_lt_one).congr_fun _ measurableSet_Ioi
  intro x hx
  have hx0 : 0 < x := zero_lt_one.trans hx
  symm
  change x^(e+2)*(1/x^k)^n = x^((e:ℝ)+2-(k:ℝ)*(n:ℝ))
  rw [← Real.rpow_natCast x (e+2), one_div, inv_pow, ← pow_mul,
      ← Real.rpow_natCast x (k*n), ← Real.rpow_neg hx0.le,
      ← Real.rpow_add hx0]
  push_cast
  ring_nf

theorem outerUpper_integrable (j : Fin 11) : IntegrableOn (outerUpper j) (Ioi 1) := by
  unfold outerUpper
  apply Integrable.div_const
  apply inversePowerIntegrable
  fin_cases j <;> norm_num [activeSum,activeRows,Finset.sum_filter,Fin.sum_univ_succ]

theorem outerLower_integrable (j : Fin 11) : IntegrableOn (outerLower j) (Ioi 1) := by
  unfold outerLower
  split
  · exact integrable_zero _ _ _
  · apply Integrable.div_const
    apply inversePowerIntegrable
    fin_cases j <;> norm_num [activeSum,activeRows,Finset.sum_filter,Fin.sum_univ_succ]

theorem outerUpper_integral (j : Fin 11) :
    (∫ x in Ioi 1, outerUpper j x) =
      1 / ((j.val+3:ℝ)*(j.val+4)-(activeSum j:ℝ)-3) / (j.val+4) := by
  unfold outerUpper
  rw [integral_div, inversePowerIntegral]
  · push_cast; ring
  · fin_cases j <;> norm_num [activeSum,activeRows,Finset.sum_filter,Fin.sum_univ_succ]

theorem outerLower_integral (j : Fin 11) :
    (∫ x in Ioi 1, outerLower j x) =
      if j.val=10 then 0 else
        1 / ((j.val+4:ℝ)*(j.val+4)-(activeSum j:ℝ)-3) / (j.val+4) := by
  unfold outerLower
  split
  · simp
  · rw [integral_div, inversePowerIntegral]
    · push_cast; ring
    · fin_cases j <;> norm_num [activeSum,activeRows,Finset.sum_filter,Fin.sum_univ_succ]

#print axioms outerUpper_integral
#print axioms outerLower_integral
end
end ChapterSixVolume

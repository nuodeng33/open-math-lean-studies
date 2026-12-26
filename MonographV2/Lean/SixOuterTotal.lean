import SixOuterIntegral
open Set MeasureTheory
open scoped BigOperators ENNReal
namespace ChapterSixVolume
noncomputable section

def outerTerm (x : ℝ) : ℝ :=
  x^2*(1/x^3)^3/3-∑ j:Fin 11, (outerUpper j x-outerLower j x)

theorem outerTerm_integrable : IntegrableOn outerTerm (Ioi 1) := by
  have ha : IntegrableOn (fun x:ℝ=>x^2*(1/x^3)^3/3) (Ioi 1) := by
    apply Integrable.div_const
    change IntegrableOn (fun x:ℝ=>x^2*(1/x^3)^3) (Ioi 1)
    exact inversePowerIntegrable 0 3 3 (by norm_num)
  have hb : IntegrableOn (fun x:ℝ=>∑ j:Fin 11, (outerUpper j x-outerLower j x)) (Ioi 1) := by
    unfold IntegrableOn
    apply integrable_finsetSum
    intro j _
    exact (outerUpper_integrable j).sub (outerLower_integrable j)
  exact ha.sub hb

theorem outerTerm_integral :
    (∫ x in Ioi 1, outerTerm x) = (876869381/2164322160-1/3)/3 := by
  have ha : IntegrableOn (fun x:ℝ=>x^2*(1/x^3)^3/3) (Ioi 1) := by
    apply Integrable.div_const
    change IntegrableOn (fun x:ℝ=>x^2*(1/x^3)^3) (Ioi 1)
    exact inversePowerIntegrable 0 3 3 (by norm_num)
  have hb : IntegrableOn (fun x:ℝ=>∑ j:Fin 11, (outerUpper j x-outerLower j x)) (Ioi 1) := by
    unfold IntegrableOn
    apply integrable_finsetSum
    intro j _
    exact (outerUpper_integrable j).sub (outerLower_integrable j)
  unfold outerTerm
  rw [integral_sub ha hb,integral_div]
  have h1 := inversePowerIntegral 0 3 3 (by norm_num)
  have h1' : (∫ x in Ioi (1:ℝ), x^2*(1/x^3)^3)=1/6 := by convert h1 using 1; norm_num
  rw [h1',integral_finsetSum]
  · have he (j : Fin 11) :
      (∫ x in Ioi 1, outerUpper j x-outerLower j x) =
       1 / ((j.val+3:ℝ)*(j.val+4)-(activeSum j:ℝ)-3) / (j.val+4) -
       (if j.val=10 then 0 else
        1 / ((j.val+4:ℝ)*(j.val+4)-(activeSum j:ℝ)-3) / (j.val+4)) := by
      rw [integral_sub (outerUpper_integrable j) (outerLower_integrable j),outerUpper_integral,outerLower_integral]
    simp_rw [he]
    norm_num [Fin.sum_univ_succ,activeSum,activeRows,Finset.sum_filter]
  · intro j _
    exact (outerUpper_integrable j).sub (outerLower_integrable j)

#print axioms outerTerm_integrable
#print axioms outerTerm_integral
end
end ChapterSixVolume

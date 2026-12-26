import AmbientExtract
open Set Polynomial SignBudget
namespace MF01.General
noncomputable section

theorem actualDcoeff_e {m:ℕ} (z:NormalizedSource m) {j:ℕ} (hj:j+1<m) :
    (centerExtract z).d (j+2) j=eRaw m z.val (j+1) := by
  rw [←translated_difference_coeff hj z (-actualCenter z)]
  unfold centerExtract actualDcoeff rawDifference
  rw [C_mul_comp,sub_comp,coeff_C_mul,coeff_sub]
  change _ = (1/2:ℝ)*((shiftedLine z (actualCenter z) (j+1) (2*(j+1))).coeff (2^j)-
    (shiftedLine z (actualCenter z) (j+1) (2*(j+1)+1)).coeff (2^j))
  dsimp only
  rw [show j+2-1=j+1 by omega]
  ring

theorem ambientExtractData_chart {m:ℕ} (hm:2≤m) (z:{z:RawWeights m // z∈fullDegree m}) :
    ambientExtractData m (rawChartHomeo m z).val.1=centerExtract (rawNormalizationHomeo m z).1 := by
  change ambientExtractData m (normalizedFreeEquiv m (rawNormalizationHomeo m z).1).val = _
  exact ambientExtractData_matches _ hm

theorem patternSheet_signGuard {m:ℕ} (_hm:2≤m) (p:SignPattern m)
    (z:{z:RawWeights m // z∈fullDegree m})
    (hz:(rawChartHomeo m z).val∈ambientPatternSheet m p)
    {i : ℕ} (hi : 4 ≤ i) (him : i ≤ m) :
    (centerExtract (rawNormalizationHomeo m z).1).d i (i-2)≠0 := by
  have he := actualDcoeff_e (rawNormalizationHomeo m z).1 (j:=i-2) (by omega)
  rw [show i-2+2=i by omega,show i-2+1=i-1 by omega] at he
  rw [he]
  have hi' : (3 : ℕ) ≤ i - 1 := by omega
  have hsign := hz.2.2 ⟨i-1,by omega⟩ hi'
  change strictSign (extendSign p.2.2 (i-1))
    (eRaw m (fillFree m (normalizedFreeEquiv m (rawNormalizationHomeo m z).1).val) (i-1)) at hsign
  rw [fillFree_normalized] at hsign
  exact strictSign_nonzero hsign

end
end MF01.General

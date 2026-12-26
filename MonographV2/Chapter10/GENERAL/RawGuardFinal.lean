import ActualExclusionBridge
import ActualBadCells
import ActualSignGuards
namespace MF01.General
open Polynomial Set SignBudget
noncomputable section
theorem actualGoodAmbient_guard {m:ℕ} (hm:3 ≤ m) (p:SignPattern m)
    (z:{z:RawWeights m // z∈fullDegree m})
    (hz:(rawChartHomeo m z).val∈actualGoodAmbient m p) :
    unitLocalGood m (centerExtract (rawNormalizationHomeo m z).1) := by
  apply unitLocalGood_of_direct hm _ (normalizedLambda_nonzero _)
  let x:=(rawChartHomeo m z).val
  let Pz:=centerExtract (rawNormalizationHomeo m z).1
  have hx:x∈chartDomain m:=(rawChartHomeo m z).property
  have hP:ambientExtractData m x.1=Pz:=ambientExtractData_chart (by omega) z
  have hs (i:ℕ) (hi:4 ≤ i) (him:i ≤ m):Pz.d i (i-2)≠0 := patternSheet_signGuard (by omega) p z hz.1 hi him
  have hbad (i:ActualBadIndex m):x∉actualBad m i := by
    intro h
    exact hz.2 (mem_iUnion.mpr ⟨i,h⟩)
  refine ⟨?_,?_⟩
  · intro h4
    refine ⟨hs 4 le_rfl h4,?_⟩
    let i:ActualBadIndex m:=⟨⟨4,by omega⟩,le_rfl⟩
    have h:=hbad i
    have hb:actualBad m i=fourthRawBad m h4:=by
      unfold actualBad
      rw [dite_eq_left (show i.val.val=4 from rfl)]
    rw [hb,fourthRawBad_iff_pair h4 x hx,hP] at h
    change ¬(lowS Pz.d*lowT Pz.d=0 ∧ fourthF Pz.u Pz.d*fourthG Pz.u Pz.d=0) at h
    push Not at h
    by_cases hn:lowS Pz.d*lowT Pz.d=0
    · exact Or.inr (h hn)
    · exact Or.inl hn
  · intro k hk hkm
    refine ⟨?_,?_⟩
    · simpa [Pz,gateE,show k+3-2=k+1 by omega] using hs (k+3) (by omega) hkm
    · let i:ActualBadIndex m:=⟨⟨k+3,by omega⟩,by change 4 ≤ k+3; omega⟩
      have h:=hbad i
      have hb:actualBad m i=higherRawBad m (k+3) (by omega) hkm := by
        unfold actualBad
        rw [dite_eq_right (show i.val.val≠4 from by dsimp [i]; omega)]
      rw [hb,higherRawBad_iff_pair hk hkm x hx,hP] at h
      exact h
#print axioms actualGoodAmbient_guard
end
end MF01.General

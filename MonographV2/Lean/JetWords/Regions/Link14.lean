import JetWords.Regions.Link13
import JetWords.Regions.Link02
import JetWords.Regions.Link03
import JetWords.Regions.Link11
import JetWords.Regions.Link12

-- SevenOriginalCellDilation.lean
section
open Polynomial MultiplicationBudget
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 500000
attribute [local irreducible] sevenRawPhysicalPolynomial sevenRawMonomial

/-- Original normalized high parameters agree exactly with the original
centered monic coefficient list, then use the already verified complete
raw monomial identity (all 45 coefficients). -/
theorem originalCellRawMonomial_eq (R cShift:ℝ) (hR:0<R) (z:Fin 37→ℝ) (u:Fin 2→ℝ)
    (Y:ℕ→ℝ) (hcenter:Y 44=1 ∧ Y 43=0)
    (hu0:u 0=Y 41) (hu1:u 1=Y 39)
    (hcShift:cShift=20*(Y 42/22)) (hz0:z 0=Y 42/R^2):
    sevenRawPhysicalPolynomial (sevenOriginalNormalize R Y) (z 0/22)
      (originalHighGamma R u) (originalHighDelta R cShift u)=
      sevenRawMonomial (sevenOriginalNormalize R Y):=by
  have hc:z 0/22=sevenOriginalNormalize R Y 42/22:=by
    simp only [hz0,sevenOriginalNormalize]
  have hγ:originalHighGamma R u=sevenOriginalNormalize R Y 41:=by
    simp only [originalHighGamma,sevenOriginalNormalize,hu0]
  have hΔ:originalHighDelta R cShift u=sevenOriginalNormalize R Y 39-
      20*(sevenOriginalNormalize R Y 42/22)*sevenOriginalNormalize R Y 41:=by
    rw [sevenOriginalNormalize_delta R Y hR.ne']
    unfold originalHighDelta
    rw [hu0,hu1,hcShift]
  rw [hc,hγ,hΔ]
  exact sevenRawPhysicalMonomial_eq _ (sevenOriginalNormalize_top R Y hcenter)
#print axioms originalCellRawMonomial_eq
end
end ChapterSixVolume
end

-- SevenOriginalPhysicalCellConsumer.lean
section
open Polynomial MultiplicationBudget Set
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
attribute [local irreducible] originalPhysicalCellGood actualFinPrefixGood actualPhysicalPrefixRows
attribute [local irreducible] sevenRawPhysicalPolynomial sevenRawMonomial
theorem originalPhysicalCellGood_computes_from_mode0_rows
    (R cShift:ℝ) (hR:0<R) (z:Fin 37→ℝ) (hz:|z 0|≤1)
    (n k:ℕ) (u:Fin 2→ℝ) (hcell:u∈originalPhysicalCellGood R cShift z n k)
    (Y:ℕ→ℝ) (hcenter:Y 44=1 ∧ Y 43=0)
    (hu0:u 0=Y 41) (hu1:u 1=Y 39)
    (hcShift:cShift=20*(Y 42/22))
    (hz0:z 0=Y 42/R^2)
    (hy:∀ j∈slots,Y j/R^(44-j)=actualPhysicalPrefixRows (fun i:Fin 36=>z i.succ) j)
    (hrows:SevenMode0AllRows):
    Computes (inputs ℝ) 7 (sevenRawMonomial Y):=by
  obtain ⟨ht0,ht,hk,hκ⟩:=originalCellGood_TK R cShift z n k u hcell
  have hγ:=originalCellGamma_abs R hR u
  have hΔ:=originalCellDelta_abs R cShift hR u ht0
  have hprefix:=originalCellGood_prefix R cShift z n k u hcell
  have hc:|z 0/22|=|z 0|/22:=by rw [abs_div];norm_num
  have h:Computes (inputs ℝ) 7
      (sevenRawPhysicalPolynomial (sevenOriginalNormalize R Y) (z 0/22)
        (originalHighGamma R u) (originalHighDelta R cShift u)) :=
    sevenPhysicalWindow_computes_from_mode0_rows (n+1) k (z 0/22)
      (originalHighGamma R u) (originalHighDelta R cShift u) |z 0|
      (originalHighT R u) (originalHighK R cShift u)
      (by omega) ht0 ht hk hκ (abs_nonneg _) hz hc hγ hΔ (fun i:Fin 36=>z i.succ) hprefix
      (sevenOriginalNormalize R Y) hy hrows
  rw [originalCellRawMonomial_eq R cShift hR z u Y hcenter hu0 hu1 hcShift hz0] at h
  exact sevenRawMonomial_computes_dilate R hR.ne' Y h
#print axioms originalPhysicalCellGood_computes_from_mode0_rows
end
end ChapterSixVolume
end

-- SevenOriginalFailureZero.lean
section
open Set Polynomial MultiplicationBudget
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

/-- Exact physical success predicate consumed by the independently
verified failure integral. It covers both the original high residual
complement and every original nested residual cell, for the same
centered monic 45-coefficient polynomial. Gamma=0 is the separately
null high-coordinate boundary. -/
theorem sevenOriginalFailureZero_computes
    (hrows:SevenMode0AllRows) (cert:∀ i:Fin 10,SevenCentralCheckedBox i)
    (R cShift:ℝ) (hR:0<R) (z:Fin 37→ℝ) (hz:|z 0|≤1)
    (u:Fin 2→ℝ) (Y:ℕ→ℝ) (hTop:Y 44=1 ∧ Y 43=0) (hγ:Y 41≠0)
    (hu0:u 0=Y 41) (hu1:u 1=Y 39)
    (hcShift:cShift=20*(Y 42/22)) (hz0:z 0=Y 42/R^2)
    (hy:∀ j∈slots,Y j/R^(44-j)=actualPhysicalPrefixRows (fun i:Fin 36=>z i.succ) j)
    (h42:|Y 42|≤R^2) (hWeighted:∀ j∈slots,|Y j|≤R^(44-j))
    (hzero:originalPhysicalFailureFn R cShift z u=0):
    Computes (inputs ℝ) 7 (sevenRawMonomial Y):=by
  rcases originalPhysicalFailureFn_zero_cases R cShift z u hzero with hout|⟨n,k,hcell⟩
  · have hu:u=![Y 41,Y 39]:=by
      funext i
      fin_cases i
      · exact hu0
      · exact hu1
    rw [hu,hcShift] at hout
    exact sevenOriginalOutsideTKBad_computes hrows cert R Y hR.le hTop hγ h42 hWeighted hout
  · exact originalPhysicalCellGood_computes_from_mode0_rows R cShift hR z hz n.val k.val u hcell
      Y hTop hu0 hu1 hcShift hz0 hy hrows

#print axioms sevenOriginalFailureZero_computes
end
end ChapterSixVolume
end

-- SevenOriginalCertifiedGoodComputes.lean
section
open MeasureTheory Set Polynomial MultiplicationBudget
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 300000
attribute [local irreducible] originalCertifiedGood43 originalCertifiedGood originalCertifiedGoodAt sevenOriginalPhysicalSplit sevenOriginalCoefficients physicalAnchorRadius physicalAnchorDirection physicalAnchorShift originalPhysicalFailureSet originalPhysicalFailureFn

/-- Every point of the true certified measurable 43-dimensional good set
has the actual seven-product program once the original two numeric certificate
families are supplied. No additional pointwise assumptions remain. -/
theorem originalCertifiedGood43_computes (hrows : SevenMode0AllRows)
    (cert : ∀ i:Fin 10, SevenCentralCheckedBox i) (y:Fin 43→ℝ)
    (hy:y∈originalCertifiedGood43) :
    Computes (inputs ℝ) 7 (sevenRawMonomial (sevenOriginalCoefficients y)) := by
  let p:=sevenOriginalPhysicalSplit y
  let low:=p.1.1
  let u:=p.1.2
  let Y:=sevenOriginalCoefficients y
  unfold originalCertifiedGood43 at hy
  have hg : p.1∈originalCertifiedGood := hy.1
  unfold originalCertifiedGood at hg
  obtain ⟨a,ha⟩:=mem_iUnion.mp hg
  obtain ⟨b,hb⟩:=mem_iUnion.mp ha
  unfold originalCertifiedGoodAt at hb
  let R:=physicalAnchorRadius a low
  let z:=physicalAnchorDirection a b low
  let c:=physicalAnchorShift a b low
  have hanchor : low∈actualAnchorPartitionSet (a,b):=hb.1
  have guards:=originalPhysicalCoefficient_guards a b y hanchor
  change 0<R ∧ |z 0|≤1 ∧ c=20*(Y 42/22) ∧ z 0=Y 42/R^2 ∧
    |Y 42|≤R^2 ∧ (∀ j∈slots,|Y j|≤R^(44-j)) ∧
    (∀ j∈slots,Y j/R^(44-j)=actualPhysicalPrefixRows (fun i:Fin 36=>z i.succ) j) at guards
  obtain ⟨hR,hz,hc,hz0,h42,hWeighted,hrow⟩:=guards
  have hf:u∉originalPhysicalFailureSet R c z:=hb.2.1
  have hγu:u 0≠0:=fun h=>hb.2.2 (Or.inl h)
  obtain ⟨hu0,hu1⟩:=originalSplit_high_pair y
  change u 0=Y 41 at hu0
  change u 1=Y 39 at hu1
  have hγ:Y 41≠0:=hu0 ▸ hγu
  have hzero:originalPhysicalFailureFn R c z u=0 := by
    unfold originalPhysicalFailureFn
    exact Set.indicator_of_notMem hf _
  exact sevenOriginalFailureZero_computes hrows cert R c hR z hz u Y
    (sevenOriginalCoefficients_top y) hγ hu0 hu1 hc hz0 hrow h42 hWeighted hzero

#print axioms originalCertifiedGood43_computes
end
end ChapterSixVolume
end

-- SevenOriginalProbabilityBridge.lean
section
open MeasureTheory Set MultiplicationBudget
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 300000

/-- The original degree-44 coefficient law admits a measurable sufficient set
of real seven-product outputs of probability strictly above 98.2722%.
This bridges the original exact interval certificate families to the full
measured output claim. No measurability assumption on the unrestricted
set of all computable outputs is needed. -/
theorem originalSeven_volume_from_certificates (hrows : SevenMode0AllRows)
    (cert : ∀ i : Fin 10, SevenCentralCheckedBox i) :
    ∃ S : Set (Fin 43 → ℝ), MeasurableSet S ∧
      (982722/1000000 : ℝ) < ((cubeLaw (Fin 43)) S).toReal ∧
      (∀ y ∈ S, Computes (inputs ℝ) 7
        (sevenRawMonomial (sevenOriginalCoefficients y))) := by
  exact ⟨originalCertifiedGood43, originalCertifiedGood43_measurable,
    originalCertifiedGood43_volume_strict,
    fun y hy => originalCertifiedGood43_computes hrows cert y hy⟩

theorem originalSeven_outer_volume_from_certificates (hrows : SevenMode0AllRows)
    (cert : ∀ i : Fin 10, SevenCentralCheckedBox i) :
    (982722/1000000 : ℝ) <
      ((cubeLaw (Fin 43)) {y | Computes (inputs ℝ) 7
        (sevenRawMonomial (sevenOriginalCoefficients y))}).toReal := by
  obtain ⟨S, _, hvol, hS⟩ := originalSeven_volume_from_certificates hrows cert
  exact hvol.trans_le (ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono (fun y hy => hS y hy)))

#print axioms originalSeven_volume_from_certificates
#print axioms originalSeven_outer_volume_from_certificates
end
end ChapterSixVolume
end

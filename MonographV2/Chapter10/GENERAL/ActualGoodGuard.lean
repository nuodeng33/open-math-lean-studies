import RawLocalSection
namespace MF01.General
open Polynomial Set SignBudget
open MF01.FourBoundary
noncomputable section
def directGateGood (m:ℕ) (p:CenteredData):Prop :=
  (4≤m → fourthE p.d≠0 ∧ (lowS p.d*lowT p.d≠0 ∨ fourthF p.u p.d*fourthG p.u p.d≠0)) ∧
  ∀ k,2≤k → k+3≤m → gateE p.d k≠0 ∧
    ¬pairDependent (phi (canonicalFlag p.u p.d) k (gateD p.u p.d (k-1)))
      (phi (canonicalFlag p.u p.d) k (gateK p.u p.d k))

lemma minor_nonzero_of_good (A B:R3) (e:ℝ) (he:e≠0) (h:¬pairDependent A B) :
    ∃ i j,minor (-A) (e^2•B) i j≠0 := by
  classical
  unfold pairDependent at h
  push Not at h
  obtain ⟨i,j,hij⟩:=h
  refine ⟨i,j,?_⟩
  have he':e^2≠0:=pow_ne_zero _ he
  have H:minor (-A) (e^2•B) i j= -(e^2)*(A i*B j-A j*B i) := by
    simp only [minor,Pi.neg_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [H]
  exact mul_ne_zero (neg_ne_zero.mpr he') (sub_ne_zero.mpr hij)

theorem unitLocalGood_of_direct {m:ℕ} (hm:3≤m) (p:CenteredData) (hl:p.lambda≠0)
    (h:directGateGood m p) : unitLocalGood m p := by
  refine ⟨h.1,?_⟩
  intro k hk hkm
  have hf:=unitOutput_topPlus p m (by omega) hl
  obtain ⟨_,hA,hB,_⟩:=higherData_exact p.u p.d m (p.unitOutput m) hf k hk hkm
  rw [hA,hB]
  exact minor_nonzero_of_good _ _ _ (h.2 k hk hkm).1 (h.2 k hk hkm).2

theorem raw_actual_open_of_direct {m:ℕ} (hm:3≤m) (z:RawWeights m) (hz:z∈fullDegree m)
    (h:directGateGood m (centerExtract (rawNormalizationHomeo m ⟨z,hz⟩).1)) :
    z∈openLocus (rawMap m) :=
  raw_actual_openLocus hm z hz (unitLocalGood_of_direct hm _ (normalizedLambda_nonzero _) h)
#print axioms raw_actual_open_of_direct
end
end MF01.General

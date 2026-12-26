module

public import AResultantGenericBase.Good
public import AResultantSample.SampleBridge

/-! Concrete exact Pencil sample certifies the localized witness. -/
@[expose] public section
namespace MultiplicationBudget.AResultant.Generic
open Polynomial
noncomputable section

variable {R : Type*} [CommRing R]
variable {K : Type*} [Field K] [CharZero K]

theorem specialized_integralQ_sample (φ : R →+* K) (p : Pencil R) (u : R)
    (hm : (C u*p.c).Monic) (hs : mapPencil φ p = SampleBridge.sample K) :
    (integralQ p.res p.c u).map φ = (SampleBridge.sample K).Q := by
  rw [integralQ_mapPencil φ p u hm,hs]
  have hm' : (C (φ u)*(SampleBridge.sample K).c).Monic := by
    have h := hm.map φ
    rw [Polynomial.map_mul,map_C] at h
    change (C (φ u)*(mapPencil φ p).c).Monic at h
    rwa [hs] at h
  have hu : φ u ≠ 0 := by
    intro hz
    exact hm'.ne_zero (by rw [hz,C_0,zero_mul])
  exact integralQ_eq_Pencil _ _ hu hm' (SampleBridge.bounds K) (SampleBridge.c_coprime K)

/-- The only remaining work to show a real parameter family has a nonempty
principal open subset is to construct its legalized coefficient ring and the
sample specialization hs; there is no appeal to generic fraction-field eval. -/
theorem localizedWitness_ne_zero (φ : R →+* K) (p : Pencil R) (u : R)
    (hm : (C u*p.c).Monic) (hs : mapPencil φ p = SampleBridge.sample K) :
    goodProduct (integralQ p.res p.c u) p.c ≠ 0 := by
  have hq := specialized_integralQ_sample φ p u hm hs
  have hc : p.c.map φ = (SampleBridge.sample K).c := congrArg Pencil.c hs
  obtain ⟨hqdeg,hqc,hqsep⟩ := SampleBridge.sample_conditions K
  have hb := SampleBridge.bounds K
  apply witness_nonzero_of_specialization φ
  · rwa [hq]
  · rw [hc]
    exact hb.c
  · rwa [hq,hc]
  · rwa [hq]
  · rw [hc]
    exact SampleBridge.c_coprime K

end
end MultiplicationBudget.AResultant.Generic

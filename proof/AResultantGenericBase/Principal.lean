module

public import AResultantGenericBase.ClearDenom

/-! One explicit principal open in the source coefficient ring, with the leading
coefficient inverted only in the localization. Extra factors (axes, other
label tests) can be included when their independent nonzero witness is known. -/
@[expose] public section
namespace MultiplicationBudget.AResultant.Generic
open Polynomial
noncomputable section

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

theorem mapPencil_comp (f : R →+* S) (g : S →+* T) (p : Pencil R) :
    mapPencil g (mapPencil f p) = mapPencil (g.comp f) p := by
  cases p
  simp [mapPencil,Polynomial.map_map]

variable [Algebra R S] [Nontrivial S] (p : Pencil R) [IsLocalization.Away p.c.leadingCoeff S]

def localPencil : Pencil S := mapPencil (algebraMap R S) p
def localInverse : S := IsLocalization.Away.invSelf p.c.leadingCoeff

theorem localMonic : (C (localInverse (S:=S) p)*(localPencil (S:=S) p).c).Monic := by
  apply monic_C_mul_of_mul_leadingCoeff_eq_one
  have hunit : IsUnit (algebraMap R S p.c.leadingCoeff) := IsLocalization.Away.algebraMap_isUnit _
  change localInverse (S:=S) p * ((p.c.map (algebraMap R S)).leadingCoeff) = 1
  rw [leadingCoeff_map_of_leadingCoeff_ne_zero _ hunit.ne_zero,mul_comm]
  exact IsLocalization.Away.mul_invSelf _

def localGood (extra : R) : S :=
  algebraMap R S extra * goodProduct
    (integralQ (localPencil (S:=S) p).res (localPencil (S:=S) p).c (localInverse (S:=S) p))
    (localPencil (S:=S) p).c

def principalOpenNumerator (extra : R) : R :=
  openNumerator p.c.leadingCoeff (localGood (S:=S) p extra)

variable {K : Type*} [Field K] [CharZero K]

theorem principal_sample_nonzero (φ : R →+* K) (extra : R)
    (hx : φ p.c.leadingCoeff ≠ 0) (he : φ extra ≠ 0)
    (hs : mapPencil φ p = SampleBridge.sample K) :
    φ (principalOpenNumerator (S:=S) p extra) ≠ 0 := by
  apply openNumerator_nonzero_at_sample p.c.leadingCoeff φ hx
  let ψ : S →+* K := IsLocalization.Away.lift _ (isUnit_iff_ne_zero.mpr hx)
  have hψ : ψ.comp (algebraMap R S) = φ := IsLocalization.Away.lift_comp _ _
  have hsp : mapPencil ψ (localPencil (S:=S) p) = SampleBridge.sample K := by
    rw [localPencil,mapPencil_comp,hψ,hs]
  have hq := specialized_integralQ_sample ψ _ _ (localMonic (S:=S) p) hsp
  have hc : (localPencil (S:=S) p).c.map ψ = (SampleBridge.sample K).c := congrArg Pencil.c hsp
  obtain ⟨hqd,hqc,hqs⟩ := SampleBridge.sample_conditions K
  have hg := goodProduct_ne_zero _ _ hqd (SampleBridge.bounds K).c hqc hqs (SampleBridge.c_coprime K)
  change ψ (localGood (S:=S) p extra) ≠ 0
  unfold localGood
  rw [map_mul,map_goodProduct,hq,hc]
  have hxe : ψ (algebraMap R S extra) = φ extra := congrArg (fun f : R →+* K => f extra) hψ
  rw [hxe]
  exact mul_ne_zero he hg

theorem principal_source_nonzero (φ : R →+* K) (extra : R)
    (hx : φ p.c.leadingCoeff ≠ 0) (he : φ extra ≠ 0)
    (hs : mapPencil φ p = SampleBridge.sample K) : principalOpenNumerator (S:=S) p extra ≠ 0 := by
  intro h
  exact principal_sample_nonzero (S:=S) p φ extra hx he hs (by rw [h,map_zero])

theorem principal_conditions (φ : R →+* K) (extra : R)
    (hb : (mapPencil φ p).Bounds) (hop : φ (principalOpenNumerator (S:=S) p extra) ≠ 0) :
    φ extra ≠ 0 ∧ (mapPencil φ p).Q.natDegree=22 ∧ IsCoprime (mapPencil φ p).Q (mapPencil φ p).c ∧
      (mapPencil φ p).Q.Separable ∧ IsCoprime (mapPencil φ p).c (mapPencil φ p).c.derivative := by
  obtain ⟨ψ,hψ,hv⟩ := specialization_of_openNumerator p.c.leadingCoeff φ (localGood (S:=S) p extra) hop
  have hsp : mapPencil ψ (localPencil (S:=S) p) = mapPencil φ p := by
    rw [localPencil,mapPencil_comp,hψ]
  have hm : (C (ψ (localInverse (S:=S) p))*(mapPencil φ p).c).Monic := by
    have h := (localMonic (S:=S) p).map ψ
    rw [Polynomial.map_mul,map_C] at h
    change (C (ψ (localInverse (S:=S) p))*(mapPencil ψ (localPencil (S:=S) p)).c).Monic at h
    rwa [hsp] at h
  have hu : ψ (localInverse (S:=S) p) ≠ 0 := by
    intro hz
    exact hm.ne_zero (by rw [hz,C_0,zero_mul])
  have hxe : ψ (algebraMap R S extra) = φ extra := congrArg (fun f : R →+* K => f extra) hψ
  unfold localGood at hv
  rw [map_mul,hxe,mul_ne_zero_iff] at hv
  have hg := hv.2
  rw [map_goodProduct,integralQ_mapPencil _ _ _ (localMonic (S:=S) p),hsp] at hg
  change goodProduct _ (mapPencil ψ (localPencil (S:=S) p)).c ≠ 0 at hg
  rw [hsp] at hg
  exact ⟨hv.1,pencil_conditions_of_goodProduct _ _ hu hm hb hg⟩

end
end MultiplicationBudget.AResultant.Generic

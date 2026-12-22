module

public import Mathlib.RingTheory.Spectrum.Prime.Chevalley
public import Mathlib.RingTheory.Nullstellensatz

/-! A dominant polynomial family over an algebraically closed field contains a principal open in its image on points. -/
@[expose] public section
namespace MultiplicationBudget.ComplexChart
open Topology MvPolynomial
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 2000000

open PrimeSpectrum in
theorem spectrum_open {R S : Type*} [CommRing R] [CommRing S] [IsDomain S]
    (f : R →+* S) (hp : f.FinitePresentation) (hi : Function.Injective f) :
    ∃ u : R, u ≠ 0 ∧ ∀ y : PrimeSpectrum R, u ∉ y.asIdeal → y ∈ Set.range (comap f) := by
  obtain ⟨T,hT⟩ := exists_constructibleSetData_iff.mpr (isConstructible_range_comap hp)
  let x : PrimeSpectrum S := ⟨⊥,inferInstance⟩
  have hb : (comap f x).asIdeal = ⊥ := Ideal.comap_bot_of_injective _ hi
  have hx : comap f x ∈ T.toSet := hT.symm ▸ (Set.mem_range_self x : comap f x ∈ Set.range (comap f))
  simp only [ConstructibleSetData.toSet,Set.mem_iUnion,BasicConstructibleSetData.toSet,
    Set.mem_sdiff,PrimeSpectrum.mem_zeroLocus,Set.singleton_subset_iff,SetLike.mem_coe,hb,
    Ideal.mem_bot] at hx
  obtain ⟨C,hC,hg,hf⟩ := hx
  refine ⟨C.f,hf,fun y hy => ?_⟩
  rw [← hT,ConstructibleSetData.toSet]
  refine Set.mem_iUnion₂.mpr ⟨C,hC,?_,?_⟩
  · rw [PrimeSpectrum.mem_zeroLocus]
    exact Set.Subset.trans hg (show (↑(⊥ : Ideal R) : Set R) ⊆ ↑y.asIdeal from
      fun _ h => (bot_le : (⊥ : Ideal R) ≤ y.asIdeal) h)
  · rwa [PrimeSpectrum.mem_zeroLocus,Set.singleton_subset_iff,SetLike.mem_coe]

variable {K ι σ : Type*} [Field K] [Finite ι] [Finite σ]

theorem finite_presentation (P : ι → MvPolynomial σ K) :
    (aeval P : MvPolynomial ι K →ₐ[K] MvPolynomial σ K).toRingHom.FinitePresentation := by
  apply RingHom.FinitePresentation.of_finiteType.mp
  apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap K (MvPolynomial ι K))
  have h : (aeval P : MvPolynomial ι K →ₐ[K] MvPolynomial σ K).toRingHom.comp
      (algebraMap K (MvPolynomial ι K)) = algebraMap K (MvPolynomial σ K) := by
    apply RingHom.ext
    intro r
    exact (aeval P).commutes r
  rw [h]
  exact RingHom.finiteType_algebraMap.mpr inferInstance

def points (P : ι → MvPolynomial σ K) (x : σ → K) (i : ι) : K := eval x (P i)

omit [Finite ι] [Finite σ] in
theorem substitute (P : ι → MvPolynomial σ K) (x : σ → K) (q : MvPolynomial ι K) :
    eval (points P x) q = eval x (aeval P q) := by
  have h : (aeval (points P x) : MvPolynomial ι K →ₐ[K] K) =
      (aeval x).comp (aeval P) := by
    ext i
    rw [aeval_X,AlgHom.comp_apply,aeval_X,aeval_eq_eval]
    rfl
  have e := DFunLike.congr_fun h q
  simpa only [AlgHom.comp_apply,aeval_eq_eval] using e

omit [Finite ι] in
theorem lift_point [IsAlgClosed K] (P : ι → MvPolynomial σ K) (y : ι → K)
    (h : pointToPoint (k := K) y ∈ Set.range (PrimeSpectrum.comap (aeval P).toRingHom)) :
    y ∈ Set.range (points P) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨M,hm,hM⟩ := Ideal.exists_le_maximal p.asIdeal p.isPrime.ne_top
  obtain ⟨x,rfl⟩ := eq_vanishingIdeal_singleton_of_isMaximal K hm
  refine ⟨x,funext fun i => ?_⟩
  have h₁ : X i - C (y i) ∈ (pointToPoint (k := K) y).asIdeal := by
    change X i - C (y i) ∈ vanishingIdeal K {y}
    rw [mem_vanishingIdeal_singleton_iff,map_sub,aeval_X,aeval_C]
    exact sub_self _
  rw [← hp,PrimeSpectrum.comap_asIdeal,Ideal.mem_comap] at h₁
  have hx := (mem_vanishingIdeal_singleton_iff _ _).mp (hM h₁)
  change aeval x (aeval P (X i - C (y i))) = 0 at hx
  rw [map_sub,aeval_X,aeval_C,map_sub,AlgHom.commutes,aeval_eq_eval] at hx
  exact sub_eq_zero.mp hx

theorem principal_in_range [IsAlgClosed K] (P : ι → MvPolynomial σ K)
    (hi : Function.Injective (aeval P : MvPolynomial ι K →ₐ[K] MvPolynomial σ K)) :
    ∃ u : MvPolynomial ι K, u ≠ 0 ∧ ∀ y, eval y u ≠ 0 → y ∈ Set.range (points P) := by
  obtain ⟨u,hu,h⟩ := spectrum_open _ (finite_presentation P) hi
  refine ⟨u,hu,fun y hy => lift_point P y (h _ ?_)⟩
  change u ∉ vanishingIdeal K {y}
  rwa [mem_vanishingIdeal_singleton_iff,aeval_eq_eval]

end
end MultiplicationBudget.ComplexChart

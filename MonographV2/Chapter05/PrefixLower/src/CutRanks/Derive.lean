module

public import Mathlib.RingTheory.Smooth.Field
public import Mathlib.Algebra.TrivSqZeroExt.Ideal
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.Algebra.Module.LinearMap.Rat

@[expose] public section
namespace MultiplicationBudget.CutRanks
open Polynomial
noncomputable section

open TrivSqZeroExt

variable {ι K : Type} [Field K] [CharZero K] {x : ι → K}

theorem smooth_field (F : Type) [Field F] [CharZero F] (L : Type) [Field L] [Algebra F L] :
    Algebra.FormallySmooth F L := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis F L
  have := hs.isAlgebraic_field
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hs.1

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem smooth_subalgebra (s : Set K) : Algebra.FormallySmooth (Algebra.adjoin ℚ s) K := by
  have : Algebra.FormallySmooth (Algebra.adjoin ℚ s) (IntermediateField.adjoin ℚ s) :=
    .of_isLocalization (nonZeroDivisors _)
  have := smooth_field (IntermediateField.adjoin ℚ s) K
  exact Algebra.FormallySmooth.comp _ (IntermediateField.adjoin ℚ s) _

abbrev DualNumber (K : Type) := TrivSqZeroExt K K

def sectionDerivative (φ : K →+* DualNumber K) (hφ : ∀ a, (φ a).fst = a) :
    Derivation ℚ K K := by
  let d : K →+ K :=
    { toFun := fun a => (φ a).snd
      map_zero' := by rw [map_zero,snd_zero]
      map_add' := by intro a b;rw [map_add,snd_add] }
  apply Derivation.mk' d.toRatLinearMap
  intro a b
  change (φ (a*b)).snd = a • (φ b).snd + b • (φ a).snd
  rw [map_mul,snd_mul,hφ,hφ]
  change a * _ + (φ a).snd * b = a * _ + b * _
  rw [mul_comm _ b]

theorem lift_subalgebra (S : Subalgebra ℚ K) [Algebra.FormallySmooth S K]
    (σ : S →ₐ[ℚ] DualNumber K) (hσ : ∀ z, (σ z).fst = z.val) :
    ∃ φ : K →+* DualNumber K, (∀ z, (φ z).fst = z) ∧ ∀ z : S, φ z.val = σ z := by
  let : Algebra S (DualNumber K) := σ.toRingHom.toAlgebra
  let π : DualNumber K →ₐ[S] K :=
    { (fstHom ℚ K K).toRingHom with commutes' := hσ }
  have surj : Function.Surjective π := fst_surjective
  have nil : IsNilpotent (RingHom.ker π.toRingHom) := ⟨2,kerIdeal_sq K K⟩
  let φ := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id S K) π surj nil
  exact ⟨φ.toRingHom,Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id S K) π surj nil,
    fun z => φ.commutes z⟩

/-- Independent coordinates can be differentiated in all prescribed
directions, even in an ambient field of infinite transcendence degree. -/
theorem prescribe (h : AlgebraicIndependent ℚ x) (w : ι → K) :
    ∃ d : Derivation ℚ K K, ∀ i, d (x i) = w i := by
  let S := Algebra.adjoin ℚ (Set.range x)
  let y : ι → DualNumber K := fun i => (⟨x i,w i⟩ : DualNumber K)
  let σ : S →ₐ[ℚ] DualNumber K :=
    (MvPolynomial.aeval y).comp h.aevalEquiv.symm.toAlgHom
  have eq (p : MvPolynomial ι ℚ) : σ (h.aevalEquiv p) = MvPolynomial.aeval y p := by
    simp [σ]
  have proj : (fstHom ℚ K K).comp (MvPolynomial.aeval y) = MvPolynomial.aeval x := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
    rfl
  have hs (z : S) : (σ z).fst = z.val := by
    obtain ⟨p,rfl⟩ := h.aevalEquiv.surjective z
    rw [eq]
    exact (DFunLike.congr_fun proj p).trans (h.algebraMap_aevalEquiv p).symm
  have : Algebra.FormallySmooth S K := smooth_subalgebra _
  obtain ⟨φ,hφ,hit⟩ := lift_subalgebra S σ hs
  refine ⟨sectionDerivative φ hφ,fun i => ?_⟩
  change (φ (x i)).snd = w i
  have hh := hit (h.aevalEquiv (MvPolynomial.X i))
  change φ (algebraMap S K (h.aevalEquiv (MvPolynomial.X i))) = σ _ at hh
  rw [h.algebraMap_aevalEquiv,MvPolynomial.aeval_X,eq,MvPolynomial.aeval_X] at hh
  rw [hh]
  rfl

end
end MultiplicationBudget.CutRanks

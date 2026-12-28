module

public import AffineB.Eliminate

/-! Function fields of square polynomial maps over the rationals. The interface will also apply after either reflection. -/
@[expose] public section
namespace MultiplicationBudget.AffineB
open Polynomial OrderedB MvPolynomial
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 1800000

namespace Square
open scoped nonZeroDivisors

variable {m : ℕ} (f : Fin m → MP m)

abbrev L (m : ℕ) := FractionRing (MP m)
def gens (m : ℕ) : Fin m → L m := algebraMap (MP m) (L m) ∘ MvPolynomial.X
def output := substitute f (gens m)
def K : IntermediateField ℚ (L m) := IntermediateField.adjoin ℚ (Set.range (output f))
def degree := Module.finrank (K f) (L m)
def label (i : Fin m) : K f := ⟨output f i,IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self i)⟩

lemma output_independent (hf : AlgebraicIndependent ℚ f) :
    AlgebraicIndependent ℚ (output f) := by
  have hi := IsFractionRing.injective (MP m) (L m)
  have h := hf.map (f := IsScalarTower.toAlgHom ℚ (MP m) (L m)) hi.injOn
  have he : (IsScalarTower.toAlgHom ℚ (MP m) (L m)) ∘ f = output f := by
    funext i
    change algebraMap (MP m) (L m) (f i) = MvPolynomial.aeval (gens m) (f i)
    rw [gens,← ReflectionB.Ultra.natural_eval,MvPolynomial.aeval_X_left_apply]
  exact he ▸ h

theorem finite (hf : AlgebraicIndependent ℚ f) : FiniteDimensional (K f) (L m) := by
  have : Algebra.IsAlgebraic (MP m) (L m) := IsLocalization.isAlgebraic (L m) (MP m)⁰
  have hx : IsTranscendenceBasis ℚ (gens m) :=
    (IsTranscendenceBasis.mvPolynomial (Fin m) ℚ).algebraMap_comp
  have hb := (output_independent f hf).isTranscendenceBasis_of_trdeg_le_of_finite
    hx.cardinalMk_eq_trdeg.symm.le
  have : Algebra.IsAlgebraic (K f) (L m) := hb.isAlgebraic_field
  have : Algebra.EssFiniteType (MP m) (L m) := .of_isLocalization _ (MP m)⁰
  have : Algebra.EssFiniteType ℚ (L m) := .comp ℚ (MP m) _
  have : Algebra.EssFiniteType (K f) (L m) := .of_comp ℚ (K f) (L m)
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

variable {E : Type} [Field E] [CharZero E] {v w : Fin m → E}

theorem preimage_independent (hv : AlgebraicIndependent ℚ v) (hw : substitute f w = v) :
    AlgebraicIndependent ℚ w := by
  refine algebraicIndependent_iff.mpr fun g hg => ?_
  by_contra h
  obtain ⟨p,hp,hq⟩ := avoid f h
  exact hq w (by rw [hw];exact fun e => hp (algebraicIndependent_iff.mp hv p e)) hg

lemma natural {D : Type} [Field D] [CharZero D] (a : E →+* D) (x : Fin m → E) :
    a ∘ substitute f x = substitute f (a ∘ x) :=
  funext fun i => ReflectionB.Ultra.natural_eval a x (f i)

end Square

end
end MultiplicationBudget.AffineB

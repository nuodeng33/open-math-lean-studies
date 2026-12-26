import ActualPencilBase
open Polynomial
namespace MultiplicationBudget.BReflection.Semilinear
open MultiplicationBudget.StagesB MultiplicationBudget.OrderedB MultiplicationBudget.AffineB
open MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
attribute [local instance] Polynomial.algebra

def trueParam : PencilSource := algebraMap PolySource PencilSource X

def trueCoefficients : P31 →+* PencilSource :=
  (algebraMap PolySource PencilSource).comp C

def trueNormalized : Fin 31 → PencilSource :=
  trueCoefficients ∘ MvPolynomial.X

def trueLabels (f : Fin 31 → PolySource) (hf : Function.Injective (familyPolySub f))
    (j : Fin 31) : PencilSource :=
  baseEmbedding f hf (C (algebraMap P31 (L 31) (MvPolynomial.X j)))

theorem trueParam_sign : fractionSign P31 trueParam = -trueParam := by
  rw [trueParam,fractionSign_poly,polynomialSign_X,map_neg]

theorem trueNormalized_sign (j : Fin 31) :
    fractionSign P31 (trueNormalized j) = trueNormalized j := by
  change fractionSign P31 (algebraMap PolySource PencilSource (C (MvPolynomial.X j))) = _
  rw [fractionSign_poly,polynomialSign_C]
  rfl

theorem trueLabels_eq (f : Fin 31 → PolySource) (hf : Function.Injective (familyPolySub f))
    (j : Fin 31) : trueLabels f hf j = algebraMap PolySource PencilSource (f j) := by
  have h := baseEmbedding_poly f hf (C (MvPolynomial.X j))
  change baseEmbedding f hf (Polynomial.map (algebraMap P31 (L 31)) (C (MvPolynomial.X j))) =
    algebraMap PolySource PencilSource (familyPolySub f (C (MvPolynomial.X j))) at h
  rw [map_C,polySub_C] at h
  have e : familyCoeffSub f (MvPolynomial.X j) = f j := MvPolynomial.aeval_X _ j
  rw [e] at h
  exact h

theorem eval_trueParam (p : PolySource) :
    (p.map trueCoefficients).eval trueParam = algebraMap PolySource PencilSource p := by
  have h : eval₂RingHom trueCoefficients trueParam = algebraMap PolySource PencilSource := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [coe_eval₂RingHom,eval₂_C]
      rfl
    · simp only [coe_eval₂RingHom,eval₂_X]
      rfl
  rw [eval_map]
  exact DFunLike.congr_fun h p

theorem true_scaledOne :
    scaledMap₁ trueParam trueNormalized = trueLabels familyOne familyOne_injective := by
  funext j
  rw [scaledMap₁,trueNormalized,←map_family₁,eval_trueParam,trueLabels_eq]
  rfl

theorem true_scaledTwo :
    scaledMap₂ trueParam trueNormalized = trueLabels familyTwo familyTwo_injective := by
  funext j
  rw [scaledMap₂,trueNormalized,←map_family₂,eval_trueParam,trueLabels_eq]
  rfl

theorem true_unscaledOne :
    values (F (scale src₁ trueParam trueNormalized)) =
      scale dst₁ trueParam (trueLabels familyOne familyOne_injective) := by
  rw [deformation₁,true_scaledOne]

theorem true_unscaledTwo :
    G₀ (scale src₂ trueParam trueNormalized) =
      scale dst₂ trueParam (trueLabels familyTwo familyTwo_injective) := by
  rw [deformation₂,true_scaledTwo]

#print axioms true_unscaledOne
#print axioms true_unscaledTwo
#print axioms trueNormalized_sign
#print axioms trueParam_sign
end
end MultiplicationBudget.BReflection.Semilinear

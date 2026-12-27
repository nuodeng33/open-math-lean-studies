import FiniteSourceMap
import PencilActualMap

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MF25.BGenericSquare
open scoped nonZeroDivisors
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 15000
attribute [local instance] Polynomial.algebra

variable {T E : Type} [CommRing T] [Algebra ℚ T] [Field E] [Algebra ℚ E]

lemma normalizedSource_embedding (i : T →+* PencilSource) (x : Fin 31 → T) (t : T)
    (hx : ∀ j, i (x j) = trueNormalized j) (ht : i t = trueParam) :
    i.comp (normalizedSourceMap x t) = algebraMap PolySource PencilSource := by
  have he : i.comp (MvPolynomial.aeval x).toRingHom = trueCoefficients := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact DFunLike.congr_fun (Subsingleton.elim
        ((i.comp (MvPolynomial.aeval x).toRingHom).comp MvPolynomial.C)
        (trueCoefficients.comp MvPolynomial.C)) r
    · intro j
      change i (MvPolynomial.aeval x (MvPolynomial.X j)) = _
      rw [MvPolynomial.aeval_X]
      exact hx j
  apply Polynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply,normalizedSourceMap_C]
    exact DFunLike.congr_fun he a
  · rw [RingHom.comp_apply,normalizedSourceMap_X]
    exact ht

lemma generic_label_injection (f : Fin 31 → PolySource) (hf : Function.Injective (familyPolySub f))
    (i : T →+* PencilSource) (hi : Function.Injective i)
    (b : PencilBase →+* T) (hb : i.comp b = baseEmbedding f hf)
    (x : Fin 31 → T) (hx : ∀ j, i (x j) = trueNormalized j)
    (Q : T →ₐ[ℚ] E) (ht : Q (b X) = 0) :
    Function.Injective ((MvPolynomial.aeval (Q ∘ x)).toRingHom.comp (familySpecial f)) := by
  let φ := normalizedSourceMap x (b X)
  have ht' : i (b X) = trueParam := (DFunLike.congr_fun hb X).trans (baseEmbedding_X _ _)
  have hiφ : i.comp φ = algebraMap PolySource PencilSource :=
    normalizedSource_embedding i x (b X) hx ht'
  let a : L 31 →+* E := Q.toRingHom.comp (b.comp (C : L 31 →+* PencilBase))
  have he : (MvPolynomial.aeval (Q ∘ x)).toRingHom.comp (familySpecial f) =
      a.comp (algebraMap P31 (L 31)) := by
    apply RingHom.ext
    intro c
    have H : φ (familyPolySub f (C c)) = b (C (algebraMap P31 (L 31) c)) := by
      apply hi
      have H₁ := DFunLike.congr_fun hiφ (familyPolySub f (C c))
      have H₂ := DFunLike.congr_fun hb (C (algebraMap P31 (L 31) c))
      have H₃ := baseEmbedding_poly f hf (C c)
      change baseEmbedding f hf (Polynomial.map (algebraMap P31 (L 31)) (C c)) =
        algebraMap PolySource PencilSource (familyPolySub f (C c)) at H₃
      rw [map_C] at H₃
      exact H₁.trans (H₂.trans H₃).symm
    have hr := DFunLike.congr_fun (normalizedSourceMap_residue x (b X) Q ht) (familyPolySub f (C c))
    have hp := DFunLike.congr_fun (polySub_special f) (C c)
    change (familyPolySub f (C c)).eval 0 = familySpecial f ((C c : PolySource).eval 0) at hp
    change Q (φ (familyPolySub f (C c))) =
      MvPolynomial.aeval (Q ∘ x) ((familyPolySub f (C c)).eval 0) at hr
    rw [H,hp,eval_C] at hr
    exact hr.symm
  rw [he]
  exact a.injective.comp (IsFractionRing.injective _ _)

lemma sourceDVR_ext (g h : FiniteCenterRing →+* PencilSource)
    (he : ∀ p, g (sourceToDVR p) = h (sourceToDVR p)) : g = h := by
  apply IsLocalization.ringHom_ext (zeroPrime (L 31)).primeCompl
  apply IsLocalization.ringHom_ext (M:=(nonZeroDivisors P31).map (C : P31 →+* PolySource))
  exact RingHom.ext he

variable [IsLocalRing T]

theorem finite_normalized_factor (f : Fin 31 → PolySource) (hf : Function.Injective (familyPolySub f))
    (i : T →+* PencilSource) (hi : Function.Injective i)
    (b : PencilBase →+* T) (hb : i.comp b = baseEmbedding f hf)
    (x : Fin 31 → T) (hx : ∀ j, i (x j) = trueNormalized j)
    (Q : T →ₐ[ℚ] E) (hQ : Function.Surjective Q) (ht : Q (b X) = 0) :
    ∃ k : FiniteCenterRing →+* T, IsLocalHom k ∧ i.comp k = finiteCenterToField := by
  have h := generic_label_injection f hf i hi b hb x hx Q ht
  obtain ⟨k,hk,hp⟩ := normalized_finite_source_factor f x (b X) Q hQ ht h
  refine ⟨k,hk,sourceDVR_ext _ _ ?_⟩
  intro p
  rw [RingHom.comp_apply,hp,finiteCenterToField_poly]
  have ht' : i (b X) = trueParam := (DFunLike.congr_fun hb X).trans (baseEmbedding_X _ _)
  exact DFunLike.congr_fun (normalizedSource_embedding i x _ hx ht') p

#print axioms generic_label_injection
#print axioms finite_normalized_factor
end
end MultiplicationBudget.BReflection.Semilinear

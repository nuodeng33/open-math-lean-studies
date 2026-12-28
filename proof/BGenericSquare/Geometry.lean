module
public import BGenericSquare.Fields

/-! Geometric fibers of an arbitrary dominant square family, retaining
the given rational algebra on the extension field. -/
@[expose] public section
namespace MF25.BGenericSquare
open MultiplicationBudget
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000

variable {m : ℕ} {E : Type} [Field E] [Algebra ℚ E]

def asRational {D : Type} [Field D] [Algebra ℚ D] (g : D →+* E) : D →ₐ[ℚ] E :=
  { g with commutes' := fun r => DFunLike.congr_fun (Subsingleton.elim (g.comp (algebraMap ℚ D)) (algebraMap ℚ E)) r }

def evalLift (x : Fin m → E) (hx : AlgebraicIndependent ℚ x) : L m →ₐ[ℚ] E :=
  asRational (IsFractionRing.lift (algebraicIndependent_iff_injective_aeval.mpr hx))

lemma evalLift_var (x : Fin m → E) (hx : AlgebraicIndependent ℚ x) (i : Fin m) :
    evalLift x hx (vars m i) = x i := by
  have h : Function.Injective (MvPolynomial.aeval x : P m →ₐ[ℚ] E) :=
    algebraicIndependent_iff_injective_aeval.mpr hx
  exact (IsFractionRing.lift_algebraMap h (MvPolynomial.X i)).trans (MvPolynomial.aeval_X _ _)

def targetMap (f : Fin m → P m) (hf : AlgebraicIndependent ℚ f)
    (y : Fin m → E) (hy : AlgebraicIndependent ℚ y) : K f →ₐ[ℚ] E :=
  let v := (labels_independent f hf).aevalEquivField.symm
  let e : K f →+* L m :=
    { toFun := fun p => v p
      map_one' := map_one v
      map_zero' := map_zero v
      map_mul' := map_mul v
      map_add' := map_add v }
  asRational ((evalLift y hy).toRingHom.comp e)

lemma targetMap_gen (f : Fin m → P m) (hf : AlgebraicIndependent ℚ f)
    (y : Fin m → E) (hy : AlgebraicIndependent ℚ y) (i : Fin m) :
    targetMap f hf y hy (gen f i) = y i := by
  have he : (labels_independent f hf).aevalEquivField (vars m i) = gen f i := by
    apply Subtype.ext
    exact ((labels_independent f hf).aevalEquivField_algebraMap_apply_coe
      (MvPolynomial.X i)).trans (MvPolynomial.aeval_X _ _)
  change evalLift y hy ((labels_independent f hf).aevalEquivField.symm (gen f i)) = _
  rw [←he,AlgEquiv.symm_apply_apply,evalLift_var]

lemma evalLift_restrict (f : Fin m → P m) (hf : AlgebraicIndependent ℚ f)
    (y : Fin m → E) (hy : AlgebraicIndependent ℚ y)
    (x : Fin m → E) (hx : AlgebraicIndependent ℚ x) (h : pointEval f x = y) :
    (evalLift x hx).comp (K f).val = targetMap f hf y hy := by
  apply IntermediateField.adjoin_algHom_ext ℚ
  rintro _ ⟨i,rfl⟩
  change evalLift x hx (algebraMap (P m) (L m) (f i)) = targetMap f hf y hy (gen f i)
  rw [eval_under,targetMap_gen,show evalLift x hx ∘ vars m = x from funext (evalLift_var x hx)]
  exact congrFun h i

theorem geometric_card (f : Fin m → P m) (hf : AlgebraicIndependent ℚ f)
    [IsAlgClosed E] (y : Fin m → E) (hy : AlgebraicIndependent ℚ y) :
    Nat.card {x : Fin m → E // pointEval f x = y} = Module.finrank (K f) (L m) := by
  let : Algebra (K f) E := (targetMap f hf y hy).toRingHom.toAlgebra
  let := target_finite f hf
  let lift : (L m →ₐ[K f] E) → {x : Fin m → E // pointEval f x = y} :=
    fun g => ⟨g ∘ vars m, by
      let gq := asRational g.toRingHom
      funext i
      change MvPolynomial.aeval (gq ∘ vars m) (f i) = _
      rw [←eval_under]
      exact (g.commutes (gen f i)).trans (targetMap_gen f hf y hy i)⟩
  have hb : Function.Bijective lift := by
    constructor
    · intro g h he
      exact AlgHom.toRingHom_injective (AffineB.Square.field_ext (congrArg Subtype.val he))
    · rintro ⟨x,h⟩
      have hx := preimage_independent x f (by
        change AlgebraicIndependent ℚ (pointEval f x)
        rw [h]
        exact hy)
      let g : L m →ₐ[K f] E :=
        { (evalLift x hx).toRingHom with commutes' := fun k => DFunLike.congr_fun (evalLift_restrict f hf y hy x hx h) k }
      exact ⟨g,Subtype.ext (funext (evalLift_var x hx))⟩
  exact (Nat.card_congr (Equiv.ofBijective lift hb).symm).trans
    (Nat.card_eq_fintype_card.trans (AlgHom.card ..))

#print axioms targetMap_gen
#print axioms evalLift_restrict
#print axioms geometric_card
end
end MF25.BGenericSquare

module

public import AffineB.Square

/-! Actual geometric points are the field embeddings, with no identifications under the involutions. -/
@[expose] public section
namespace MultiplicationBudget.AffineB
open Polynomial OrderedB
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 1800000

namespace Square
open scoped nonZeroDivisors

variable {m : ℕ} (μ : Fin m → MP m) (hμ : AlgebraicIndependent ℚ μ)
variable {E : Type} [Field E] [CharZero E] {w v : Fin m → E}

def base (h : AlgebraicIndependent ℚ v) : (K μ) →ₐ[ℚ] E :=
  (IntermediateField.adjoin ℚ (Set.range v)).val.comp
    ((output_independent μ hμ).aevalEquivField.symm.trans h.aevalEquivField).toAlgHom

lemma base_value (h : AlgebraicIndependent ℚ v) (i : Fin m) :
    base μ hμ h (label μ i) = v i := by
  have hx : (output_independent μ hμ).aevalEquivField (gens m i) = label μ i := by
    apply Subtype.ext
    exact ((output_independent μ hμ).aevalEquivField_algebraMap_apply_coe (MvPolynomial.X i)).trans
      (MvPolynomial.aeval_X _ _)
  change ((h.aevalEquivField ((output_independent μ hμ).aevalEquivField.symm (label μ i))) : E) = v i
  rw [← hx,AlgEquiv.symm_apply_apply]
  exact (h.aevalEquivField_algebraMap_apply_coe (MvPolynomial.X i)).trans (MvPolynomial.aeval_X _ _)

def realize (h : AlgebraicIndependent ℚ w) : (L m) →ₐ[ℚ] E :=
  let f : (L m) →+* E := (IntermediateField.adjoin ℚ (Set.range w)).val.toRingHom.comp
    h.aevalEquivField.toRingEquiv.toRingHom
  { f with commutes' := fun r => DFunLike.congr_fun (Subsingleton.elim (f.comp (algebraMap ℚ (L m))) (algebraMap ℚ E)) r }

lemma realize_value (h : AlgebraicIndependent ℚ w) : realize h ∘ gens m = w :=
  funext fun i => (h.aevalEquivField_algebraMap_apply_coe (MvPolynomial.X i)).trans (MvPolynomial.aeval_X _ _)

lemma realize_extends (hv : AlgebraicIndependent ℚ v) (hw : AlgebraicIndependent ℚ w)
    (e : substitute μ w = v) :
    (realize hw).comp (K μ).val = base μ hμ hv := by
  have hv' : (realize hw).toRingHom ∘ output μ = v := by
    rw [output,natural]
    change substitute μ (realize hw ∘ gens m) = v
    rwa [realize_value]
  apply IntermediateField.adjoin_algHom_ext ℚ
  rintro _ ⟨i,rfl⟩
  exact (congrFun hv' i).trans (base_value μ hμ hv i).symm

omit [CharZero E] in
lemma field_ext {f g : (L m) →+* E} (h : f ∘ gens m = g ∘ gens m) : f = g := by
  apply IsLocalization.ringHom_ext (MP m)⁰
  refine MvPolynomial.ringHom_ext ?_ (fun i => congrFun h i)
  exact fun r => DFunLike.congr_fun (Subsingleton.elim
    ((f.comp (algebraMap (MP m) (L m))).comp MvPolynomial.C)
    ((g.comp (algebraMap (MP m) (L m))).comp MvPolynomial.C)) r

def Fiber (v : Fin m → E) := {w : Fin m → E // substitute μ w = v}

theorem model (hv : AlgebraicIndependent ℚ v) :
    let _ : Algebra (K μ) E := (base μ hμ hv).toRingHom.toAlgebra
    Nonempty (((L m) →ₐ[(K μ)] E) ≃ Fiber μ v) := by
  let _ : Algebra (K μ) E := (base μ hμ hv).toRingHom.toAlgebra
  let F : ((L m) →ₐ[(K μ)] E) → Fiber μ v := fun f => ⟨f ∘ gens m,by
    change substitute μ (f.toRingHom ∘ gens m) = v
    rw [← natural]
    exact funext fun i => (f.commutes (label μ i)).trans (base_value μ hμ hv i)⟩
  apply Nonempty.intro
  apply Equiv.ofBijective F
  constructor
  · intro f g he
    exact AlgHom.toRingHom_injective (field_ext (congrArg Subtype.val he))
  rintro ⟨w,e⟩
  have hw := preimage_independent μ hv e
  let f : (L m) →ₐ[(K μ)] E := {
    (realize hw).toRingHom with
    commutes' := fun r => DFunLike.congr_fun (realize_extends μ hμ hv hw e) r }
  exact ⟨f,Subtype.ext (realize_value hw)⟩

include hμ in
theorem geometric [IsAlgClosed E] (hv : AlgebraicIndependent ℚ v) :
    Finite (Fiber μ v) ∧ Nat.card (Fiber μ v) = degree μ := by
  let _ : Algebra (K μ) E := (base μ hμ hv).toRingHom.toAlgebra
  let _ := finite μ hμ
  obtain ⟨e⟩ := model μ hμ hv
  exact ⟨Finite.of_equiv (L m →ₐ[K μ] E) e,
    (Nat.card_congr e.symm).trans (Nat.card_eq_fintype_card.trans (AlgHom.card ..))⟩

end Square

end
end MultiplicationBudget.AffineB

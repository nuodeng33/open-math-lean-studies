module

public import ReflectionB.Independent

/-! Geometric points of the original ordered fiber at independent labels. -/
@[expose] public section
namespace MultiplicationBudget.ReflectionB
open OrderedB MvPolynomial Set IntermediateField
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 2000000

open scoped nonZeroDivisors

variable {E : Type} [Field E] [CharZero E] {w v : Slots E}

def base (h : AlgebraicIndependent ℚ v) : Kfield →ₐ[ℚ] E :=
  (IntermediateField.adjoin ℚ (Set.range v)).val.comp
    (family_independent.aevalEquivField.symm.trans h.aevalEquivField).toAlgHom

lemma base_value (h : AlgebraicIndependent ℚ v) (i : Fin 33) :
    base h (label i) = v i := by
  have hx : family_independent.aevalEquivField (generators i) = label i := by
    apply Subtype.ext
    exact (family_independent.aevalEquivField_algebraMap_apply_coe (MvPolynomial.X i)).trans
      (aeval_X _ _)
  change ((h.aevalEquivField (family_independent.aevalEquivField.symm (label i))) : E) = v i
  rw [← hx,AlgEquiv.symm_apply_apply]
  exact (h.aevalEquivField_algebraMap_apply_coe (MvPolynomial.X i)).trans (aeval_X _ _)

def realize (h : AlgebraicIndependent ℚ w) : Lfield →ₐ[ℚ] E :=
  let f : Lfield →+* E := (IntermediateField.adjoin ℚ (Set.range w)).val.toRingHom.comp
    h.aevalEquivField.toRingEquiv.toRingHom
  { f with commutes' := fun r => DFunLike.congr_fun (Subsingleton.elim (f.comp (algebraMap ℚ Lfield)) (algebraMap ℚ E)) r }

lemma realize_value (h : AlgebraicIndependent ℚ w) : realize h ∘ generators = w :=
  funext fun i => (h.aevalEquivField_algebraMap_apply_coe (MvPolynomial.X i)).trans (aeval_X _ _)

lemma realize_extends (hv : AlgebraicIndependent ℚ v) (hw : AlgebraicIndependent ℚ w)
    (e : vec (raw w) = v) :
    (realize hw).comp Kfield.val = base hv := by
  have hv' : (realize hw).toRingHom ∘ family = v := by
    rw [family,map_vec]
    change vec (raw (realize hw ∘ generators)) = v
    rwa [realize_value]
  apply IntermediateField.adjoin_algHom_ext ℚ
  rintro _ ⟨i,rfl⟩
  exact (congrFun hv' i).trans (base_value hv i).symm

omit [CharZero E] in
lemma field_ext {f g : Lfield →+* E} (h : f ∘ generators = g ∘ generators) : f = g := by
  apply IsLocalization.ringHom_ext (MP 33)⁰
  refine MvPolynomial.ringHom_ext ?_ (fun i => congrFun h i)
  exact fun r => DFunLike.congr_fun (Subsingleton.elim
    ((f.comp (algebraMap (MP 33) Lfield)).comp C)
    ((g.comp (algebraMap (MP 33) Lfield)).comp C)) r

def Fiber (v : Slots E) := {w : Slots E // vec (raw w) = v}

theorem model (hv : AlgebraicIndependent ℚ v) :
    let _ : Algebra Kfield E := (base hv).toRingHom.toAlgebra
    Nonempty ((Lfield →ₐ[Kfield] E) ≃ Fiber v) := by
  let _ : Algebra Kfield E := (base hv).toRingHom.toAlgebra
  let F : (Lfield →ₐ[Kfield] E) → Fiber v := fun f => ⟨f ∘ generators,by
    change vec (raw (f.toRingHom ∘ generators)) = v
    rw [← map_vec]
    exact funext fun i => (f.commutes (label i)).trans (base_value hv i)⟩
  apply Nonempty.intro
  apply Equiv.ofBijective F
  constructor
  · intro f g he
    exact AlgHom.toRingHom_injective (field_ext (congrArg Subtype.val he))
  rintro ⟨w,e⟩
  have hw := raw_independent w (by rwa [e])
  let f : Lfield →ₐ[Kfield] E := {
    (realize hw).toRingHom with
    commutes' := fun r => DFunLike.congr_fun (realize_extends hv hw e) r }
  exact ⟨f,Subtype.ext (realize_value hw)⟩

end
end MultiplicationBudget.ReflectionB

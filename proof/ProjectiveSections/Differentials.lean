module

public import ProjectiveSections.Affine

@[expose] public section
namespace MultiplicationBudget.ProjectiveSections
open CutRanks Variations Specialization Submodule
noncomputable section

open TrivSqZeroExt

variable {k L σ : Type} [Field k] [CharZero k] [Field L] [CharZero L] [Algebra k L]
  {x : σ → L}

omit [CharZero L] in
open scoped IntermediateField.algebraAdjoinAdjoin in
lemma smooth (s : Set L) : Algebra.FormallySmooth (Algebra.adjoin k s) L := by
  have : Algebra.FormallySmooth (Algebra.adjoin k s) (IntermediateField.adjoin k s) :=
    .of_isLocalization (nonZeroDivisors _)
  have := smooth_field (IntermediateField.adjoin k s) L
  exact Algebra.FormallySmooth.comp _ (IntermediateField.adjoin k s) _

omit [CharZero k] [CharZero L] in
lemma lift (S : Subalgebra k L) [Algebra.FormallySmooth S L]
    (σ : S →ₐ[k] DualNumber L) (hσ : ∀ z, (σ z).fst = z.val) :
    ∃ φ : L →+* DualNumber L, (∀ z, (φ z).fst = z) ∧ ∀ z : S, φ z.val = σ z := by
  let : Algebra S (DualNumber L) := σ.toRingHom.toAlgebra
  let π : DualNumber L →ₐ[S] L :=
    { (fstHom k L L).toRingHom with commutes' := hσ }
  have surj : Function.Surjective π := fst_surjective
  have nil : IsNilpotent (RingHom.ker π.toRingHom) := ⟨2,kerIdeal_sq L L⟩
  let φ := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id S L) π surj nil
  exact ⟨φ.toRingHom,Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id S L) π surj nil,
    fun z => φ.commutes z⟩

theorem prescribe_over (h : AlgebraicIndependent k x) (w : σ → L) :
    ∃ d : Diff L, (∀ a : k, d (algebraMap k L a) = 0) ∧ ∀ i, d (x i) = w i := by
  let S := Algebra.adjoin k (Set.range x)
  let y : σ → DualNumber L := fun i => (⟨x i,w i⟩ : DualNumber L)
  let σ : S →ₐ[k] DualNumber L :=
    (MvPolynomial.aeval y).comp h.aevalEquiv.symm.toAlgHom
  have eq (p : MvPolynomial _ k) : σ (h.aevalEquiv p) = MvPolynomial.aeval y p := by
    simp [σ]
  have proj : (fstHom k L L).comp (MvPolynomial.aeval y) = MvPolynomial.aeval x := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
    rfl
  have hs (z : S) : (σ z).fst = z.val := by
    obtain ⟨p,rfl⟩ := h.aevalEquiv.surjective z
    rw [eq]
    exact (DFunLike.congr_fun proj p).trans (h.algebraMap_aevalEquiv p).symm
  have : Algebra.FormallySmooth S L := smooth _
  obtain ⟨φ,hφ,hit⟩ := lift S σ hs
  refine ⟨sectionDerivative φ hφ,?_,fun i => ?_⟩
  · intro a
    change (φ (algebraMap k L a)).snd = 0
    have hv := hit (algebraMap k S a)
    rw [σ.commutes] at hv
    rw [show algebraMap k L a = (algebraMap k S a).val from rfl,hv]
    rfl
  change (φ (x i)).snd = w i
  have hh := hit (h.aevalEquiv (MvPolynomial.X i))
  change φ (algebraMap S L (h.aevalEquiv (MvPolynomial.X i))) = σ _ at hh
  rw [h.algebraMap_aevalEquiv,MvPolynomial.aeval_X,eq,MvPolynomial.aeval_X] at hh
  rw [hh]
  rfl

end
end MultiplicationBudget.ProjectiveSections

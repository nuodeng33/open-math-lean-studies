import SignDerivative481
import SignLinear481

/-! Excision reduces the comparison of the two chart maps to a relative
homotopy on the neighbourhood where linear interpolation avoids zero. -/
namespace MultiplicationBudget.DropUnion.Twisted481
open CategoryTheory Set TauCeti
noncomputable section

namespace SignComparison
variable {X : Type} [TopologicalSpace X]

theorem compare_on_cut (φ ψ : OpenPartialHomeomorph X SignModel) (x : X)
    (hx : x ∈ φ.source) (hy : x ∈ ψ.source) (A : SignModel ≃L[ℝ] SignModel)
    {U : Set X} (hu : U ⊆ φ.source) (hv : U ⊆ ψ.source)
    (hn : ∀ z ∈ U, z ≠ x → ∀ t : unitInterval,
      A (φ z - φ x) + (t : ℝ) • (ψ z - ψ x - A (φ z - φ x)) ≠ 0)
    (hb : x ∉ ({x}ᶜ : Set X)) :
    hom25 (centeredPair φ x hx hu hb) ≫ hom25 (derivativePair A) =
      hom25 (centeredPair ψ x hy hv hb) := by
  let f : X → SignModel := fun z => A (φ z - φ x)
  let g : X → SignModel := fun z => ψ z - ψ x
  have cf : ContinuousOn f U :=
    A.continuous.comp_continuousOn ((φ.continuousOn.mono hu).sub continuousOn_const)
  have cg : ContinuousOn g U := (ψ.continuousOn.mono hv).sub continuousOn_const
  have hf (z : X) (hz : z ∈ U) (hne : z ∈ ({x}ᶜ : Set X)) : f z ≠ 0 :=
    A.map_ne_zero_iff.mpr (sub_ne_zero.mpr ((φ.injOn.eq_iff (hu hz) hx).not.mpr hne))
  have hg (z : X) (hz : z ∈ U) (hne : z ∈ ({x}ᶜ : Set X)) : g z ≠ 0 :=
    sub_ne_zero.mpr ((ψ.injOn.eq_iff (hv hz) hy).not.mpr hne)
  have e : centeredPair φ x hx hu hb ≫ derivativePair A = evalPair U {x}ᶜ f cf hf := by
    apply TopPair.hom_ext_of_fst
    rfl
  unfold hom25
  rw [← TopPair.singularHomologyMap_comp, e]
  refine eval_homotopy (g := g) (hg := cg) (h₁ := hg)
    (fun q => f q.2 + (q.1 : ℝ) • (g q.2 - f q.2)) ?_
    (fun t z h => hn z z.property h t) ?_ ?_
  · have cf' : Continuous (fun z : U => f z) := continuousOn_iff_continuous_domRestrict.mp cf
    have cg' : Continuous (fun z : U => g z) := continuousOn_iff_continuous_domRestrict.mp cg
    exact (cf'.comp continuous_snd).add ((continuous_subtypeVal.comp continuous_fst).smul
      ((cg'.comp continuous_snd).sub (cf'.comp continuous_snd)))
  · intro z; simp
  · intro z; simp

variable [T2Space X]

theorem centered_derivative (φ ψ : OpenPartialHomeomorph X SignModel) (x : X)
    (hx : x ∈ φ.source) (hy : x ∈ ψ.source) (A : SignModel ≃L[ℝ] SignModel)
    (ha : HasFDerivAt (ψ ∘ φ.symm) A.toContinuousLinearMap (φ x)) :
    (centeredChart φ x hx).hom ≫ hom25 (derivativePair A) =
      (centeredChart ψ x hy).hom := by
  obtain ⟨U,ho,hxU,hu,hv,hn⟩ := chart_neighbourhood φ ψ x hx hy A ha
  have hb : x ∉ ({x}ᶜ : Set X) := fun h => h rfl
  have he : cutToPoint (U := U) x hb =
      TopPair.excisionMap (X := TopCat.of X) U {x}ᶜ := by
    apply TopPair.hom_ext_of_fst
    rfl
  have hi : IsIso (hom25 (cutToPoint (U := U) x hb)) := by
    rw [he]
    exact TopPair.isIso_singularHomologyMap_excisionMap_of_isClosed_subset intOp
      (X := TopCat.of X) ho isClosed_singleton (singleton_subset_iff.mpr hxU) 25
  rw [← cancel_epi (hom25 (cutToPoint (U := U) x hb)), ← Category.assoc,
    restrict_center φ x hx hu hb, restrict_center ψ x hy hv hb]
  exact compare_on_cut φ ψ x hx hy A hu hv hn hb

#print axioms centered_derivative
end SignComparison
end
end MultiplicationBudget.DropUnion.Twisted481

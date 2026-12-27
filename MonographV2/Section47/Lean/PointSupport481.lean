import Layer481
import TauCeti.AlgebraicTopology.Singular.Excision
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Basic

/-! Finite supports in an arbitrary space. Relative chains over the opposite
category give the cohomological generation statement without choosing bases. -/
namespace MultiplicationBudget.DropUnion.Twisted481
open CategoryTheory CategoryTheory.Limits Set
universe u v
variable {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [Abelian C] (R : C)

theorem point_support_ext {X : Type} [TopologicalSpace X] [T1Space X]
    {T : Set X} (hT : T.Finite) (n : ℕ) {M : C}
    {f g : M ⟶ (TopPair.ofSubset (X := TopCat.of X) Tᶜ).singularHomology R n}
    (h : ∀ x ∈ T, ∀ hx : MapsTo (𝟙 (TopCat.of X)) Tᶜ {x}ᶜ,
      f ≫ TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 _) hx) R n =
        g ≫ TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 _) hx) R n) :
    f = g := by
  have : Finite T := hT
  let U : T → Set (TopCat.of X) := fun x => {x.val}ᶜ
  have hU : Pairwise fun i j => interior (U i) ∪ interior (U j) = univ := by
    intro i j hij
    have hopen (k : T) : IsOpen (U k) := isClosed_singleton.isOpen_compl
    rw [(hopen i).interior_eq, (hopen j).interior_eq]
    refine eq_univ_of_forall fun y => ?_
    by_cases hy : y = i.val
    · exact Or.inr (fun e => hij (Subtype.ext (hy.symm.trans e)))
    · exact Or.inl hy
  have hW : (Tᶜ : Set (TopCat.of X)) = ⋂ i, U i := by
    ext y
    rw [mem_iInter]
    constructor
    · exact fun hy i e => hy ((show y = i.val from e).symm ▸ i.property)
    · exact fun hy hyt => hy ⟨y, hyt⟩ rfl
  exact TopPair.singularHomology_iInter_hom_ext R hU hW n (fun j => h _ j.property)

theorem point_support_vanish {X : Type} [TopologicalSpace X] [T1Space X]
    {T : Set X} (hT : T.Finite) (n : ℕ)
    (h : ∀ x ∈ T, IsZero ((TopPair.ofSubset (X := TopCat.of X) {x}ᶜ).singularHomology R n)) :
    IsZero ((TopPair.ofSubset (X := TopCat.of X) Tᶜ).singularHomology R n) := by
  rw [IsZero.iff_id_eq_zero]
  exact point_support_ext R hT n (fun x hx _ => (h x hx).eq_of_tgt _ _)

theorem layer_support_zero {X : Type} [TopologicalSpace X] [T1Space X]
    {k n : ℕ} {A B T : Set X} (h : Layer481 k A B T) (hn : n ≠ k) :
    IsZero ((TopPair.ofInclusion (X := TopCat.of X)
      (show B \ T ⊆ B from sdiff_subset)).singularHomology R n) := by
  let S : Set (↥B) := Subtype.val ⁻¹' T
  have hs : S.Finite := h.finite.preimage Subtype.val_injective.injOn
  have hz : IsZero ((TopPair.ofSubset (X := TopCat.of ↥B) Sᶜ).singularHomology R n) := by
    apply point_support_vanish R hs
    intro x hx
    obtain ⟨e, he⟩ := h.charts x hx
    exact TauCeti.isZero_singularHomology_complSingleton_of_ne R e he (by simp) hn
  have hsub : (Subtype.val ⁻¹' (B \ T) : Set (↥B)) = Sᶜ := by
    ext x
    exact ⟨fun hx => hx.2, fun hx => ⟨x.property, hx⟩⟩
  rw [← hsub] at hz
  let e := TopPair.ofSubsetPreimageValIso (X := TopCat.of X) (show B \ T ⊆ B from sdiff_subset)
  exact (TopPair.singularHomologyMapIso R e n).isZero_iff.mp hz

#print axioms point_support_ext
#print axioms point_support_vanish
#print axioms layer_support_zero
end MultiplicationBudget.DropUnion.Twisted481

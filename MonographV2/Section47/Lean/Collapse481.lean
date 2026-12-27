import Layer481
import TauCeti.AlgebraicTopology.Singular.Triple
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance

/-! Relative vanishing under a punctured-cell collapse. -/
namespace MultiplicationBudget.DropUnion.Twisted481
open Set CategoryTheory CategoryTheory.Limits
universe u v
variable {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [Abelian C] (R : C)
variable {X : Type} [TopologicalSpace X] {D A B : Set X}

abbrev vanishesIn (n : ℕ) (h : A ⊆ B) : Prop :=
  IsZero ((TopPair.ofInclusion (X := TopCat.of X) h).singularHomology R n)

theorem vanishes_trans {n : ℕ} {f : D ⊆ A} {g : A ⊆ B}
    (h : vanishesIn R n f) (k : vanishesIn R n g) : vanishesIn R n (f.trans g) :=
  (TauCeti.TopTriple.ofInclusions (X := TopCat.of X) f g).isZero_singularHomology_totalPair
    R n h k

theorem collapse_vanishes (n : ℕ) (hab : A ⊆ B) (K : Collapse481 B A) :
    vanishesIn R n hab := by
  let r : C(↥B, ↥A) :=
    ⟨fun x => ⟨K.H (1,x), K.finish x⟩,
      (K.H.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  let H : (ContinuousMap.id (↥B)).HomotopyRel ((ContinuousMap.inclusion hab).comp r)
      {x | x.val ∈ A} := {
    toFun := fun z => ⟨K.H z, K.stay z.1 z.2⟩
    continuous_toFun := K.H.continuous.subtype_mk _
    map_zero_left := fun x => Subtype.ext (K.start x)
    map_one_left := fun _ => rfl
    prop' := fun t x hx => Subtype.ext (K.fixed t x hx) }
  exact TopPair.isZero_singularHomology_ofInclusion_of_homotopyRel
    (X := TopCat.of X) hab r (ContinuousMap.HomotopyRel.symm H) R n

theorem vanishes_whole {n : ℕ} (h : D ⊆ univ) (hz : vanishesIn R n h) :
    IsZero ((TopPair.ofSubset (X := TopCat.of X) D).singularHomology R n) := by
  let e := TopPair.ofSubsetPreimageValIso (X := TopCat.of X) h
  let e' : TopPair.ofSubset (X := TopCat.of (↥(univ : Set X))) (Subtype.val ⁻¹' D) ≅
      TopPair.ofSubset (X := TopCat.of X) D :=
    TopPair.ofSubsetIso (Homeomorph.Set.univ X) (fun _ => Iff.rfl)
  exact (TopPair.singularHomologyMapIso R (e.symm ≪≫ e') n).isZero_iff.mp hz

#print axioms vanishesIn
#print axioms vanishes_trans
#print axioms collapse_vanishes
#print axioms vanishes_whole
end MultiplicationBudget.DropUnion.Twisted481

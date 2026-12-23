module

public import StructureCompetition.Intrinsic.BoundedProvider
public import StructureCompetition.Triangulation.Realization

/-! A simultaneous marking of the source and two subsets yields the bounded chart provider. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

open RealProjection SemiGeometry Marked Triangulation

namespace Pullback

variable {E P V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace P]
  [Fintype V] [PartialOrder V] {a : P → E} {A : Fin 3 → Set E}
  (F : FlagRealization A V)

def marks (i : Fin 3) : Set V :=
  {v | ∃ y ∈ F.K, IsGreatest (support y) v ∧ F.g y ∈ A i}

lemma stratum_iff (i : Fin 3) (x : V → ℝ) :
    x ∈ stratum F.K (marks F i) ↔ x ∈ F.K ∧ F.g x ∈ A i := by
  constructor
  · rintro ⟨hx,v,⟨y,hy,hm,hit⟩,he⟩
    exact ⟨hx,(F.marked x hx y hy v he hm i).mpr hit⟩
  rintro ⟨hx,hit⟩
  obtain ⟨v,he⟩ := F.greatest x hx
  exact ⟨hx,v,⟨x,hx,he,hit⟩,he⟩

lemma embedded_inverse (he : IsEmbedding a) (cov : range a ⊆ F.g '' F.K) :
    ∃ b : P → (V → ℝ), IsEmbedding b ∧ (∀ p, b p ∈ F.K) ∧ ∀ p, F.g (b p) = a p := by
  choose b hb heq using fun p => cov (mem_range_self p)
  let u : P → F.K := fun p => ⟨b p,hb p⟩
  let v : F.K → E := fun x => F.g x.val
  let := isCompact_iff_compactSpace.mp F.compact
  have hv : IsEmbedding v :=
    ((continuousOn_iff_continuous_domRestrict.mp F.continuous).isClosedEmbedding
      (fun x y h => Subtype.ext (F.inj x.property y.property h))).isEmbedding
  have hu : IsEmbedding u := (IsEmbedding.of_comp_iff hv).mp
    (show IsEmbedding (v ∘ u) from (show v ∘ u = a from funext heq).symm ▸ he)
  exact ⟨b,IsEmbedding.subtypeVal.comp hu,hb,heq⟩

omit [TopologicalSpace P] in
lemma inverse_graph (ha : Semi (fun x => x ∈ range a)) {b : P → (V → ℝ)}
    (hb : ∀ p, b p ∈ F.K) (he : ∀ p, F.g (b p) = a p) :
    Semi (fun z => z ∈ Diagram a b) := by
  refine (F.graph.and (ha.preimage PMap.snd)).congr ?_
  rintro ⟨x,y⟩
  constructor
  · rintro ⟨⟨hx,hg⟩,p,rfl⟩
    exact ⟨p,Prod.ext (F.inj (hb p) hx ((he p).trans hg.symm)) rfl⟩
  rintro ⟨p,hp⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp
  exact ⟨⟨hb p,he p⟩,mem_range_self _⟩

omit [TopologicalSpace P] in
lemma image_eq {b : P → (V → ℝ)} (hb : ∀ p, b p ∈ F.K)
    (he : ∀ p, F.g (b p) = a p) (i : Fin 3) {S : Set P} (hs : A i = a '' S) :
    b '' S = stratum F.K (marks F i) := by
  ext x
  rw [stratum_iff,hs]
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨hb p,p,hp,(he p).symm⟩
  rintro ⟨hx,p,hp,eq⟩
  exact ⟨p,hp,F.inj (hb p) hx ((he p).trans eq)⟩

end Pullback

theorem bounded_of_mark (P : Type) [TopologicalSpace P] (n : ℕ)
    (h : Triangulation.CanMark (SemiGeometry.Model n)) : BoundedProvider P n := by
  intro a S T he ha hs ht hb
  let A : Fin 3 → Set (Model n) := ![range a,a '' S,a '' T]
  have bound : ∀ i, Bornology.IsBounded (A i) := by
    intro i
    fin_cases i
    · exact hb
    · exact hb.subset (image_subset_range _ _)
    exact hb.subset (image_subset_range _ _)
  have semi : ∀ i, Semi (fun x => x ∈ A i) := by
    intro i
    fin_cases i
    · exact ha
    · exact hs
    exact ht
  obtain ⟨V,_,_,⟨F⟩⟩ := h A bound semi
  obtain ⟨b,emb,inside,eq⟩ := Pullback.embedded_inverse F he (F.cover 0)
  refine ⟨V,inferInstance,inferInstance,⟨⟨b,emb,Pullback.inverse_graph F ha inside eq,
    F.K,F.compact.isClosed,F.definable,F.simplex,F.chain,F.faces,
    Pullback.marks F 0,Pullback.marks F 1,Pullback.marks F 2,?_,?_,?_⟩⟩⟩
  · rw [← image_univ]
    exact Pullback.image_eq F inside eq 0 (show range a = a '' univ from image_univ.symm)
  · exact Pullback.image_eq F inside eq 1 rfl
  exact Pullback.image_eq F inside eq 2 rfl

end
end StructureCompetition.Intrinsic

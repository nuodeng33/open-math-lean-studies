module

public import StructureCompetition.Intrinsic.StableProper
public import StructureCompetition.SemiGeometry.Minima

/-! The lower bounds for arbitrary presentations extend to the empty parameter space. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

open RealProjection SemiGeometry
variable {P ι : Type} [TopologicalSpace P] {E Y : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] {e : P → E} {f : P → Y}
  {M : Set P} {L : Set Y}

omit [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] in
lemma empty_menus {A : Type} [IsEmpty A] (S : A → Set Y) (K : Set Y) (j : ℕ) :
    W S K j = sInf (∅ : Set ℝ) := by
  unfold W
  apply congrArg sInf
  apply Set.eq_empty_of_forall_notMem
  rintro _ ⟨_,⟨a,_⟩,_⟩
  exact isEmptyElim a

lemma empty_parts {Q : Type} [TopologicalSpace Q] [IsEmpty Q] (T : Set Q) :
    IsEmpty (ConnectedComponents T) := by
  constructor
  intro b
  obtain ⟨t,_⟩ := ConnectedComponents.surjective_coe b
  exact isEmptyElim t.val

theorem any_lower {Q : Type} [TopologicalSpace Q] {q : Q → P}
    (he : IsEmbedding e) (hg : Semi (fun z => z ∈ Diagram e f)) (hc : Continuous f)
    (hq : Presents e q) {K : Set Y} (hk : IsCompact K) (hn : K.Nonempty)
    {j : ℕ} (hj : 1 ≤ j) :
    W_M f K j ≤ W_R (f ∘ q) K j ∧ W_M f K j ≤ W_M (f ∘ q) K j := by
  cases isEmpty_or_nonempty P with
  | inr ne => exact presentation_lower he hg hc hq hk hn hj
  | inl em =>
    let : IsEmpty Q := ⟨fun x => isEmptyElim (q x)⟩
    let := empty_parts (stableCore f)
    let := empty_parts (stableCore (f ∘ q))
    let := empty_parts (robustLocus (f ∘ q))
    simp only [W_M,W_R,empty_menus,le_refl,and_self]

end
end StructureCompetition.Intrinsic

module

public import StructureCompetition.Intrinsic.StableOpen

/-! An open semialgebraic presentation supplies all topological hypotheses for the invariance alternatives. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace Presentations
open RealProjection SemiGeometry Contact
variable {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q] {q : Q → P}
  {X : Type} [PseudoMetricSpace X] {f : P → X}

variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {e : P → E} {g : P → Y}

def EquivalentPresentation (q : Q → P) :=
  (∀ p, IsConnected (q ⁻¹' {p})) ∨ IsProperMap q ∨ IsCoveringMap q

theorem open_presentation [Nonempty P] (he : IsEmbedding e)
    (hg : Semi (fun z => z ∈ Diagram e g)) (hc : Continuous g)
    (hq : Presents e q) (ho : IsOpenMap q) :
    openLocus (g ∘ q) = q ⁻¹' openLocus g ∧
    robustLocus (g ∘ q) = q ⁻¹' robustLocus g ∧
    (∀ i, glaeserIter (g ∘ q) i = q ⁻¹' glaeserIter g i) ∧
    stableCore (g ∘ q) = q ⁻¹' stableCore g ∧
    ∀ K : Set Y, IsCompact K → K.Nonempty →
      (∀ j ≥ 1, W_R g K j ≤ W_R (g ∘ q) K j) ∧ W_inf_R (g ∘ q) K = W_inf_R g K ∧
      (EquivalentPresentation q →
        range (fun a => closure ((g ∘ q) '' componentSet (g ∘ q) a)) =
          range (fun b => closure (g '' componentSet g b)) ∧
        ∀ j ≥ 1, W_R (g ∘ q) K j = W_R g K j) ∧
      ((∀ p, IsConnected (q ⁻¹' {p})) ∨ IsProperMap q →
        ∀ j ≥ 1, W_M (g ∘ q) K j = W_M g K j) := by
  obtain ⟨cq,sq,n,a,ha,hd⟩ := hq
  have hcomp := diagram_comp he.injective hg hd
  have : Nonempty Q := ⟨(sq (Classical.arbitrary P)).choose⟩
  let := robust_nonempty he hc hg
  let := robust_nonempty ha (hc.comp cq) hcomp
  let := stable_nonempty he hc hg
  let := stable_nonempty ha (hc.comp cq) hcomp
  let := locally_path_connected (semi_parameter hg)
  let := he.toHomeomorph.symm.locallyPathConnectedSpace
  let := locally_path_connected (semi_parameter hcomp)
  let := ha.toHomeomorph.symm.locallyPathConnectedSpace
  refine ⟨theorem2_openLocus_comp g cq ho sq,theorem2_robustLocus_comp g cq ho sq,
    glaeserIter_comp_open_surj g cq ho sq,stableCore_comp_open_surj g cq ho sq,?_⟩
  intro K hk hn
  obtain ⟨le,adaptive,same⟩ := theorem2_errors g cq ho sq hk hn
  refine ⟨le,adaptive,?_,?_⟩
  · intro h
    apply same
    rcases h with hf|hp|hv
    · exact component_surj_of_connected_fibers g cq ho sq hf
    · exact component_surj_of_isProperMap_locallyConnected g ho sq hp
    exact component_surj_of_isCoveringMap g hv sq
  rintro (hf|hp)
  · exact fun _ hj => W_M_eq_of_open_surj_connected_fibers g cq ho sq hf hk hn hj
  exact (stable_menu_open_proper he hg hc ⟨cq,sq,n,a,ha,hd⟩ ho hp hk hn).1

end Presentations

end
end StructureCompetition.Intrinsic

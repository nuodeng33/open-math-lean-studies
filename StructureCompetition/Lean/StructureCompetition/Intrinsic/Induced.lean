module

public import StructureCompetition.Intrinsic.Labels

/-! Continuous descent identifies connected components even when the spaces are empty. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace Contact
open RealProjection SemiGeometry
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {ι : Type} {c : HeightRule E ι} {S : Set E} {k : ℕ}

variable {Q P : Type} [TopologicalSpace Q] [TopologicalSpace P]
  {a : Q → E × ℝ} {e : P → E} {q : Q → P}

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
theorem Descends.components (d : Descends c k) (ha : IsEmbedding a) (he : Continuous e)
    (hq : Continuous q) (surj : Function.Surjective q)
    (h : Represents c k (range a)) (sub : MapsTo e univ c.domain)
    (comm : ∀ x, (a x).1 = e (q x)) :
    ∃ b : ConnectedComponents Q ≃ ConnectedComponents P,
      ∀ x, b (ConnectedComponents.mk x) = ConnectedComponents.mk (q x) := by
  have inj : Function.Injective hq.connectedComponentsMap := by
    intro x y hxy
    obtain ⟨u,rfl⟩ := ConnectedComponents.surjective_coe x
    obtain ⟨v,rfl⟩ := ConnectedComponents.surjective_coe y
    let g := Function.extend a ConnectedComponents.mk (fun _ => ConnectedComponents.mk u)
    have eq : ∀ z, g (a z) = ConnectedComponents.mk z := ha.injective.extend_apply _ _
    have cont : ContinuousOn g (range a) := by
      rw [← image_univ,ha.isInducing.continuousOn_image_iff,
        show g ∘ a = ConnectedComponents.mk from funext eq]
      exact ConnectedComponents.continuous_coe.continuousOn
    let : Nonempty (ConnectedComponents Q) := ⟨ConnectedComponents.mk u⟩
    obtain ⟨f,hf,ef⟩ := d (ConnectedComponents Q) _ h g cont
    have hc : Continuous (f ∘ e) := continuousOn_univ.mp (hf.comp he.continuousOn sub)
    have same (z : Q) : ConnectedComponents.mk z = (f ∘ e) (q z) := by
      rw [← eq,ef (a z) (mem_range_self _),comm]
      rfl
    exact (same u).trans ((congrArg hc.connectedComponentsLift hxy).trans (same v).symm)
  exact ⟨Equiv.ofBijective hq.connectedComponentsMap
    ⟨inj,hq.connectedComponentsMap_surjective surj⟩,fun _ => rfl⟩

end Contact

end
end StructureCompetition.Intrinsic

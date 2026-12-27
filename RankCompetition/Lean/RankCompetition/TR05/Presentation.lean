import RankCompetition.TR05.Components
import RankCompetition.StableDivergence

/-!
The tensor addition map fixes the effective data. The same stable component
works for all continuous semialgebraic presentations of these data. For each
presentation a single robust component carries infinite mass already on the
closed output of its restriction over the originally chosen region.
-/

set_option autoImplicit false
noncomputable section

open StructureCompetition StructureCompetition.SemiGeometry Set MeasureTheory
open NLA.Statements.TR06
open scoped ENNReal
namespace RankCompetition.TR05

variable {d r : ℕ} {n : Fin d → ℕ}

def Persistent (n : Fin d → ℕ) (r : ℕ) : Prop :=
  ∃ (a : Region n r) (c : ConnectedComponents (stableCore (assemble (n:=n) (r:=r)))),
    componentSet assemble a ⊆ stableComponentSet assemble c ∧
    (∫⁻ A in reach a, condition r A * GaussianWeight A ∂InducedVolume n r) = ⊤ ∧
    ∀ (Z : Type) [TopologicalSpace Z] (π : Z → tuples n r),
      Presents (Subtype.val : tuples n r → Fin r → Tensor n ℝ) π →
      ∃ u : ConnectedComponents (robustLocus (assemble ∘ π)),
        IsOpen (componentSet (assemble ∘ π) u) ∧
        IsPathConnected (componentSet (assemble ∘ π) u) ∧
        π '' componentSet (assemble ∘ π) u ⊆ stableComponentSet assemble c ∧
        (∫⁻ A in Transport.portion assemble π (componentSet assemble a) u,
          condition r A * GaussianWeight A ∂InducedVolume n r) = ⊤

theorem presentation_iff : Persistent n r ↔ ordinaryIntegral n r = ⊤ := by
  constructor
  · rintro ⟨a,_,_,h,_⟩
    exact top_unique (h.ge.trans (setLIntegral_le_lintegral _ _))
  intro ht
  obtain ⟨a,ha,hp,he⟩ := one_region ht
  have hf : Continuous (assemble (n:=n) (r:=r)) := by unfold assemble; fun_prop
  obtain ⟨c,hc,hk⟩ := Transport.fixed_component Topology.IsEmbedding.subtypeVal hf
    (graph_semi n r) ha hp.isConnected (componentSet_subset_robustLocus _ a) he
  exact ⟨a,c,hc,he,hk⟩

theorem persists_of_infinite (h : InfiniteMean n r) : Persistent n r := by
  apply presentation_iff.mpr
  rcases ENNReal.div_eq_top_iff.mp h.2.2 with hh|hh
  · exact False.elim (h.1.ne' hh.2)
  exact hh.1

end RankCompetition.TR05

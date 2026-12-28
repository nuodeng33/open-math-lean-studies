module

public import StructureCompetition.Intrinsic.MenuTransport

/-! Exact projection of paired components implies every menu identity at once. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace Contact
variable {X P Q : Type} [PseudoMetricSpace X] [TopologicalSpace P] [TopologicalSpace Q]
  {f : P → X} {q : Q → P}

lemma part_robust (g : Q → X) (j : ConnectedComponents (robustLocus g)) :
    componentSet g j = part (robustLocus g) j := by
  ext x
  exact ⟨fun ⟨h,eq⟩ => ⟨⟨x,h⟩,eq,rfl⟩,fun ⟨z,hz,eq⟩ => eq ▸ ⟨z.property,hz⟩⟩

def Simultaneous (q : Q → P) (f : P → X) :=
  ∀ K : Set X, (∀ j, W_R (f ∘ q) K j = W_M f K j) ∧
    (∀ j, W_M (f ∘ q) K j = W_M f K j) ∧
    W_inf_R (f ∘ q) K = W_inf_M f K ∧ W_inf_M (f ∘ q) K = W_inf_M f K

theorem menus_of_matches (hR : Matches q (robustLocus (f ∘ q)) (stableCore f))
    (hM : Matches q (stableCore (f ∘ q)) (stableCore f)) : Simultaneous q f := by
  obtain ⟨b,hb⟩ := hR
  obtain ⟨a,ha⟩ := hM
  have eqR (j : ConnectedComponents (robustLocus (f ∘ q))) :
      (f ∘ q) '' componentSet (f ∘ q) j = f '' stableComponentSet f (b j) := by
    rw [part_robust,Set.image_comp,hb]
    rfl
  have eqM (j : ConnectedComponents (stableCore (f ∘ q))) :
      (f ∘ q) '' stableComponentSet (f ∘ q) j = f '' stableComponentSet f (a j) := by
    rw [Set.image_comp]
    exact congrArg (Set.image f) (ha j)
  intro K
  obtain ⟨one,two⟩ := move_all (B := fun j => f '' stableComponentSet f j) b eqR K
  obtain ⟨three,four⟩ := move_all (B := fun j => f '' stableComponentSet f j) a eqM K
  exact ⟨one,three,two,four⟩
end Contact

end
end StructureCompetition.Intrinsic

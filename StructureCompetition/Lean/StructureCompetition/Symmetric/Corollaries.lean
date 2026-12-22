module

public import StructureCompetition.Symmetric.Policies

/-! Four corollaries independently checked in the P2 review, now
reproduced by the normal project build. -/

@[expose] public section

open scoped Matrix.Norms.Elementwise
namespace StructureCompetition.RankOneAtom
variable {𝕜 : Type*} [RCLike 𝕜] {n m k : ℕ}

theorem attainable_nested (hm : m ≤ k) :
    Set.range (effMap 𝕜 n m) ⊆ Set.range (effMap 𝕜 n k) := by
  rw [range_effMap_eq_rankLocus, range_effMap_eq_rankLocus]
  exact fun Y h => Nat.le_trans h hm

theorem distinct_component_outputs (h₂ : 2 ≤ m) (hm : m ≤ n) :
    (Set.range (outputs 𝕜 n m)).ncard = m + 1 := by
  obtain ⟨f, hf, he⟩ := output_signature 𝕜 h₂ hm
  have hi : Function.Injective (sigFamily 𝕜 n m) := by
    intro p q h
    obtain ⟨Y, _, hy⟩ := private_signature (𝕜 := 𝕜) p hm
    exact ((hy q).mp (h ▸ (hy p).mpr rfl)).symm
  rw [show outputs 𝕜 n m = sigFamily 𝕜 n m ∘ f from funext he, hf.range_comp,
    Set.ncard_range_of_injective hi, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem spare_pathConnected (hn : 2 ≤ n) (hm : n < m) :
    IsPathConnected (robustLocus (effMap 𝕜 n m)) := by
  have : LocallyPathConnectedSpace (Fin m → RankOneAtom 𝕜 n) :=
    (collapse_quotient (𝕜 := 𝕜) (m := m) (show 0 < n by omega)).locallyPathConnectedSpace
  exact (isOpen_robustLocus _).isConnected_iff_isPathConnected.mp (theorem1_spare hn hm).1

theorem stable_universal_attainment (hn : 2 ≤ n) {K : Set (HermMat 𝕜 n)} (hK : IsCompact K)
    (hne : K.Nonempty) (j : ℕ) (hj : 1 ≤ j) :
    W_R (effMap 𝕜 n m ∘ universalProj (effMap 𝕜 n m)) K j =
      W_inf_target (effMap 𝕜 n m) K := by
  let inst := (stableCore_component 𝕜 hn m).1
  exact ((@universal_attains _ _ _ _ (effMap 𝕜 n m) _ hK hne inst).1 j hj).trans
    (stable_menu_eq_adaptive hn K j hj)

end StructureCompetition.RankOneAtom

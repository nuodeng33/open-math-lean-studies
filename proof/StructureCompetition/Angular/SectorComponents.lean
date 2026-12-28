module

public import StructureCompetition.Angular.SectorCover

/-! Every connected component is exactly one of the open sectors between consecutive turning rays. -/

@[expose] public section

namespace StructureCompetition.Angular
open Filter Topology Set
noncomputable section

open Real

variable {d : ℕ} {f : ℂ → ℂ} {φ : ℝ → ℝ} {ν : ℤ} {t s : ℝ}

variable {a : ℝ}

theorem open_components {E I : Type*} [TopologicalSpace E] {A : Set E} {B : I → Set E}
    (ho : ∀ i, IsOpen (B i)) (hc : ∀ i, IsConnected (B i)) (hi : ∀ i, B i⊆A)
    (hs : A⊆⋃ i, B i) (hd : ∀ i j, i≠j → Disjoint (B i) (B j)) : ComponentsOf A B := by
  refine ⟨hi,hc,?_,hd⟩
  intro U hu he
  obtain ⟨x,hx⟩ := hu.nonempty
  obtain ⟨i,hix⟩ := mem_iUnion.mp (hs (he hx))
  let V := ⋃ j, ⋃ (_ : i≠j), B j
  have hv : IsOpen V := isOpen_iUnion (fun j => isOpen_iUnion (fun _ => ho j))
  have hm : Disjoint (B i) V := by
    rw [Set.disjoint_left]
    intro y hy hh
    obtain ⟨j,hj⟩ := mem_iUnion.mp hh
    obtain ⟨ne,hj'⟩ := mem_iUnion.mp hj
    exact Set.disjoint_left.mp (hd _ _ ne) hy hj'
  refine ⟨i,hu.isPreconnected.subset_left_of_subset_union (ho i) hv hm ?_ ⟨x,hx,hix⟩⟩
  intro y hy
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hs (he hy))
  rcases eq_or_ne i j with rfl|hne
  · exact Or.inl hj
  exact Or.inr (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hne,hj⟩⟩)

theorem MapData.sector_partition (h : MapData d f φ 0) (he : amplitude φ=2*π)
    (ha : φ a=bottom φ) :
    ComponentsOf (stableCore f) (piece (φ := φ) (a := a)) :=
  open_components (fun _ => rays_open isOpen_Ioo)
    (fun q => sector_connected q.property.2.2.1) h.piece_inside (h.piece_cover he ha) piece_disjoint

theorem MapData.sector_equiv (h : MapData d f φ 0) (he : amplitude φ=2*π)
    (ha : φ a=bottom φ) :
    ∃ e : Pieces φ a ≃ ConnectedComponents (stableCore f),
      ∀ q, piece q=stableComponentSet f (e q) :=
  (h.sector_partition he ha).matching (stable_components f)

theorem MapData.finite_components (h : MapData d f φ 0) (he : amplitude φ=2*π) :
    Finite (ConnectedComponents (stableCore f)) := by
  obtain ⟨a,ha⟩ := h.extremes.1
  obtain ⟨e,_⟩ := h.sector_equiv he ha
  have := neighbors_finite (h.turns_finite a)
  exact Finite.of_surjective e e.surjective

end
end StructureCompetition.Angular

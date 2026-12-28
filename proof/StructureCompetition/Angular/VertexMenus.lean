module

public import StructureCompetition.Angular.Contraction

/-! One stable component covering the closed target attains the adaptive error on every nonempty compact test. -/

@[expose] public section

namespace StructureCompetition.Angular
open Filter Topology Set
noncomputable section

open Real

variable {P F : Type*} [TopologicalSpace P]
section
variable [PseudoMetricSpace F] {f : P → F} {K : Set F}
variable {c : ConnectedComponents (stableCore f)}

theorem dense_from_component (hc : closure (f '' stableComponentSet f c)=closure (range f)) :
    closure (f '' stableCore f)=closure (range f) := by
  refine Set.Subset.antisymm (closure_mono (image_subset_range _ _)) ?_
  exact hc.symm.subset.trans (closure_mono (image_mono (stableComponentSet_subset_stableCore f c)))

theorem one_suffices (hc : closure (f '' stableComponentSet f c)=closure (range f))
    (hk : IsCompact K) (hn : K.Nonempty) {j : ℕ} (hj : 1≤j) :
    W_M f K j=W_inf_target f K := by
  let S := fun k => f '' stableComponentSet f k
  let T : Finset (ConnectedComponents (stableCore f)) := {c}
  have ht : T.Nonempty := Finset.singleton_nonempty _
  have hne : Nonempty (ConnectedComponents (stableCore f)) := ⟨c⟩
  have hs (k) : (S k).Nonempty := (stableComponentSet_nonempty f k).image f
  apply le_antisymm
  · refine (W_le_menuErr S hk hn T ht (by simpa only [T,Finset.card_singleton] using hj)).trans ?_
    have he : menuPointErr S T ht=fun y => Metric.infDist y (closure (range f)) := by
      funext y
      simp only [menuPointErr,T,Finset.inf'_singleton,strategyErr,closedAttainable,S,hc]
    rw [menuErr,he,W_inf_target]
  rw [←W_inf_M_eq_target f K (dense_from_component hc)]
  exact W_inf_le_W S hk hn hs hj
end

variable [NormedAddCommGroup F] [NormedSpace ℝ F] {d : ℕ} {C : Cone P} {f : P → F} {K : Set F}

theorem Homogeneous.vertex_menu (h : Homogeneous C d f) (hv : C.vertex∈stableCore f)
    (hk : IsCompact K) (hn : K.Nonempty) {j : ℕ} (hj : 1≤j) :
    W_M f K j=W_inf_target f K := by
  obtain ⟨c,_,hc⟩ := h.one_component hv
  exact one_suffices (c := c) (by rw [hc,closure_closure]) hk hn hj

end
end StructureCompetition.Angular

import ProfilesValue

open Set StructureCompetition
open scoped Classical Topology
noncomputable section
namespace Profiles

variable {U I : Type} [TopologicalSpace U] [Fintype I]
variable {S : U → Set I} {u : U} {z : I → ℝ}

variable [Nonempty I] [Nonempty U] {j : ℕ}

theorem hit (g : served S j) (hj : 1 ≤ j) : W_M (out S) (tests I) j = 0 := by
  apply le_antisymm
  · obtain ⟨T,h,r⟩ := g
    let V := T.image (centre S)
    have vt : V.Nonempty := by
      obtain ⟨u,hu,_⟩ := r (Classical.arbitrary I)
      exact ⟨_,Finset.mem_image_of_mem (centre S) hu⟩
    have vw : V.card ≤ j := le_trans Finset.card_image_le h
    apply le_trans (W_le_menuErr (span S) (compact I) (nonempty I) V vt vw)
    apply (menuErr_le_iff _ (nonempty I) _ _ _ (compact I)).2
    rintro _ ⟨i,rfl⟩
    obtain ⟨u,hu,b⟩ := r i
    exact le_trans (Finset.inf'_le _ (Finset.mem_image_of_mem (centre S) hu))
      (cell_hit b).le
  · exact le_trans (W_inf_nonneg (span S) (compact I) (nonempty I))
      (W_inf_le_W (span S) (compact I) (nonempty I)
        (fun c => (stableComponentSet_nonempty (out S) c).image (out S)) hj)

variable [TotallyDisconnectedSpace U]

omit [Nonempty I] [Nonempty U] [Fintype I] [TotallyDisconnectedSpace U] in
theorem gap (g : ¬served S j) (V : Finset (Island S)) (w : V.card ≤ j) :
    ∃ i, ∀ c ∈ V, i ∉ S (picked c) := by
  by_contra! h
  apply g
  refine ⟨V.image picked, Finset.card_image_le.trans w,?_⟩
  intro i
  obtain ⟨c,hc,hi⟩ := h i
  exact ⟨_,Finset.mem_image_of_mem _ hc,hi⟩

end Profiles

module

public import StructureCompetition.Transition45.Boxes

/-! Finite lists with ordered positions have one lower margin and one shared upper cutoff. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

variable {I : Type*} {x : I → Normal}

def Slack (η L : ℝ) (a : Normal) :=
  η < a.2.1 ∧ a.2.1 < L ∧ ‖a.2.2‖ < L

theorem shared_slack [Finite I] (h : ∀ i, 0 < (x i).2.1) :
    ∃ η L : ℝ, 0 < η ∧ η < L ∧ ∀ i, Slack η L (x i) := by
  have low : ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ i, η < (x i).2.1 :=
    eventually_all.mpr fun i => (eventually_lt_nhds (h i)).filter_mono nhdsWithin_le_nhds
  obtain ⟨η,pos,below⟩ := ((show ∀ᶠ η in 𝓝[>] (0:ℝ), 0 < η from self_mem_nhdsWithin).and low).exists
  have high : ∀ᶠ L : ℝ in atTop, ∀ i, (x i).2.1 < L ∧ ‖(x i).2.2‖ < L :=
    eventually_all.mpr fun i => (eventually_gt_atTop _).and (eventually_gt_atTop _)
  obtain ⟨L,lt,above⟩ := ((eventually_gt_atTop η).and high).exists
  exact ⟨η,L,pos,lt,fun i => ⟨below i,above i⟩⟩

theorem shared_pair {J : Type*} [Finite I] [Finite J] {x' : J → Normal}
    (h : ∀ i, 0 < (x i).2.1) (h' : ∀ j, 0 < (x' j).2.1) :
    ∃ η L : ℝ, 0 < η ∧ η < L ∧ (∀ i, Slack η L (x i)) ∧ (∀ j, Slack η L (x' j)) := by
  have pos : ∀ i, 0 < (Sum.elim x x' i).2.1 := by
    rintro (i|j)
    · exact h i
    exact h' j
  obtain ⟨η,L,lo,hi,all⟩ := shared_slack pos
  exact ⟨η,L,lo,hi,fun i => all (.inl i),fun j => all (.inr j)⟩

end
end StructureCompetition.Transition45

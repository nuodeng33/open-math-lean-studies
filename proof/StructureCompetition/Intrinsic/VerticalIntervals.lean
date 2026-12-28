module

public import StructureCompetition.Intrinsic.Height
public import Mathlib.Topology.Order.Compact

/-! The real heights over every base point form a nonempty compact interval. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace HeightRule
variable {P ι : Type*} [TopologicalSpace P] (c : HeightRule P ι) (k : ℕ)

def vertical (x : P) := {s : ℝ | s ∈ Icc 0 1 ∧ ∀ i, s * c.h i x ^ k ≤ c.r i x}

lemma vertical_zero (x : P) : 0 ∈ c.vertical k x :=
  ⟨⟨le_rfl,zero_le_one⟩,fun i => by simpa using c.nr i x⟩

lemma vertical_lower {x : P} {s t : ℝ} (hs : s ∈ c.vertical k x) (ht : 0 ≤ t) (le : t ≤ s) :
    t ∈ c.vertical k x :=
  ⟨⟨ht,le.trans hs.1.2⟩,fun i =>
    (mul_le_mul_of_nonneg_right le (pow_nonneg (c.nh i x) k)).trans (hs.2 i)⟩

theorem vertical_compact (x : P) : IsCompact (c.vertical k x) := by
  have hc : IsClosed {s : ℝ | ∀ i, s * c.h i x ^ k ≤ c.r i x} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le
      (continuous_id.mul continuous_const) continuous_const
  exact isCompact_Icc.inter_right hc

theorem vertical_interval (x : P) :
    ∃ a ∈ Icc (0 : ℝ) 1, c.vertical k x = Icc 0 a := by
  obtain ⟨a,ha,hm⟩ := (c.vertical_compact k x).exists_isMaxOn
    ⟨0,c.vertical_zero k x⟩ continuous_id.continuousOn
  refine ⟨a,ha.1,Set.Subset.antisymm ?_ ?_⟩
  · exact fun _ h => ⟨h.1.1,hm h⟩
  exact fun _ h => c.vertical_lower k ha h.1 h.2

theorem project_fiber (x : P) :
    c.height k '' ((c.project k) ⁻¹' {x}) = c.vertical k x := by
  ext s
  constructor
  · rintro ⟨z,h,rfl⟩
    change c.project k z = x at h
    subst x
    exact ⟨z.val.2.property,z.property⟩
  intro h
  exact ⟨⟨(x,⟨s,h.1⟩),h.2⟩,rfl,rfl⟩

end HeightRule

end
end StructureCompetition.Intrinsic

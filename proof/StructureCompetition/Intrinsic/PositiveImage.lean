module

public import StructureCompetition.Intrinsic.VerticalIntervals

/-! Positive height is possible precisely on the specified domain. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace HeightRule
variable {P ι : Type*} [TopologicalSpace P] (c : HeightRule P ι) (k : ℕ)

theorem positive_subset :
    c.project k '' c.positive k ⊆ c.domain := by
  rintro _ ⟨z,hz,rfl⟩ i he
  have zero : c.height k z * c.h i (c.project k z) ^ k ≤ c.r i (c.project k z) :=
    z.property i
  rw [he] at zero
  exact le_antisymm (le_of_not_gt fun hp => (mul_pos hz (pow_pos hp k)).not_ge zero)
    (c.nh _ _)

theorem exists_height [Finite ι] (hk : 0 < k) {x : P} (hx : x ∈ c.domain) :
    ∃ s ∈ c.vertical k x, 0 < s := by
  have h (i : ι) : ∀ᶠ s : ℝ in 𝓝[>] 0, s * c.h i x ^ k ≤ c.r i x := by
    rcases (c.nr i x).eq_or_lt with he|hp
    · exact Eventually.of_forall fun s => by rw [hx i he.symm,zero_pow hk.ne',mul_zero,he]
    have hc : Continuous (fun s : ℝ => s * c.h i x ^ k) :=
      continuous_id.mul continuous_const
    have hlt : (0:ℝ) * c.h i x ^ k < c.r i x := by rwa [zero_mul]
    exact ((hc.continuousAt.continuousWithinAt).eventually
      (gt_mem_nhds hlt)).mono (fun _ h => le_of_lt h)
  obtain ⟨s,h₁,h₂,h₃⟩ := ((eventually_all.mpr h).and
    ((eventually_mem_nhdsWithin).and
      ((eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds))).exists
  exact ⟨s,⟨⟨le_of_lt h₂,le_of_lt h₃⟩,h₁⟩,h₂⟩

theorem positive_image [Finite ι] (hk : 0 < k) :
    c.project k '' c.positive k = c.domain := by
  refine Set.Subset.antisymm (c.positive_subset k) ?_
  intro x hx
  obtain ⟨s,hs,hp⟩ := c.exists_height k hk hx
  exact ⟨⟨(x,⟨s,hs.1⟩),hs.2⟩,hp,rfl⟩

end HeightRule

end
end StructureCompetition.Intrinsic

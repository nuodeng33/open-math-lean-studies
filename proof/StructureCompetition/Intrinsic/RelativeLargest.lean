module

public import StructureCompetition.Intrinsic.RelativeRobust

/-! The full preimage of a largest relatively open restriction is largest upstairs. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace Relative
open RealProjection SemiGeometry Geometric
variable {P Q Y : Type} [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace Y]
  {f : P → Y} {q : Q → P} {L : Set Y} {M : Set P} {S : Set Q}
  {ι : Type} {c : HeightRule P ι} {k : ℕ}

variable [Finite ι]

theorem largest_upstairs (h : Largest f L M) (hl : c.Lifts k f L) (eq : c.domain = M) :
    Largest (f ∘ c.project k) L (c.project k ⁻¹' M) := by
  constructor
  · intro z hz U hu
    rcases c.zero_or_positive k z with he|hp
    · have hx : c.project k z ∈ M := hz
      rw [he] at hu
      refine mem_of_superset (h.1 _ hx _ ((c.continuous_base k).continuousAt hu)) ?_
      rintro _ ⟨x,⟨a,b⟩,rfl⟩
      exact ⟨c.base k x,⟨a,b⟩,rfl⟩
    refine mem_of_superset (c.positive_push k hl hp hu)
      (image_mono (inter_subset_inter_right _ ?_))
    exact fun x p => eq.subset (c.positive_subset k ⟨x,p,rfl⟩)
  intro T ht z hz
  exact h.2 _ (ht.image (c.continuous_project k)) ⟨z,hz,rfl⟩

theorem robust_image (h : Largest f L M) (hl : c.Lifts k f L) (eq : c.domain = M)
    (hk : 0 < k) : c.project k '' Robust (f ∘ c.project k) L = M :=
  Subset.antisymm (image_subset_iff.mpr (largest_upstairs h hl eq).robust)
    (((c.positive_image k hk).trans eq).symm.subset.trans (image_mono (positive_robust hl)))

theorem robust_test (h : Largest f L M) (hl : c.Lifts k f L) (eq : c.domain = M)
    (z : c.space k) :
    z ∈ Robust (f ∘ c.project k) L ↔ c.project k z ∈ M ∧
      (0 < c.height k z ∨ c.project k z ∈ Robust f L) := by
  constructor
  · intro hz
    refine ⟨(largest_upstairs h hl eq).robust hz,?_⟩
    rcases (robust_eq hl).subset hz with hp|⟨x,hx,rfl⟩
    · exact Or.inl hp
    exact Or.inr hx
  rintro ⟨_,s⟩
  apply (robust_eq hl).symm.subset
  rcases c.zero_or_positive k z with he|hp
  · exact s.imp_right fun hx => ⟨_,hx,he.symm⟩
  exact Or.inl hp

end Relative

end
end StructureCompetition.Intrinsic

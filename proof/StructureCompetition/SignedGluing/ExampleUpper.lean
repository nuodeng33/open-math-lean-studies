module

public import StructureCompetition.SignedGluing.SignedMarks

/-!
# Uniform upper bounds for the two signed individual tests

SIGNED-GLUING.md §3. Change the third octic row from a r² to b r²
at the right endpoint. On the fixed compact box the full coefficient
error of this change is at most a constant times |b−a|r².
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def trials (x : Params) : TestPair :=
  tests (highAt x) (lowAt x) (examplePrefix x.1).H (examplePrefix x.1).H (-1) 1

theorem trials_box {x : Params} (hx : x ∈ exampleBox) :
    ∀ i, trials x i ∈ testBox := by
  rintro (_|_)
  · exact Or.inl ⟨_,hx,rfl⟩
  exact Or.inr ⟨_,hx,rfl⟩

theorem trials_weak {x : Params} (hx : x ∈ exampleBox) :
    ∀ i, TestPoint (examplePrefix x.1) (trials x i) := by
  rintro (_|_)
  · exact box_test hx (-1)
  exact box_test hx 1

theorem epsilon_le {ι : Type*} (x : ι → TrialSpace) (σ : Bool) :
    epsilon x ≤ worstSigned σ x := by
  cases σ
  · exact min_le_right _ _
  exact min_le_left _ _

theorem individual_upper :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ r a b : ℝ, Small r a b →
      (∃ σ, 0 ≤ orient σ a ∧ 0 ≤ orient σ b) →
      epsilon (trials (signedParams r a b)) ≤ K*(|b-a| * r^2) := by
  obtain ⟨K,hK,he⟩ := uniform_lipschitz example_compact (fun x _ => sample_smooth 1 x)
  refine ⟨K,hK,?_⟩
  rintro r a b h ⟨σ,h₁,h₂⟩
  apply (epsilon_le _ σ).trans
  apply worst_le
  rintro (_|_)
  · change Metric.infDist (sampleAtPosition (-1) (signedParams r a b)) (signedImage σ) ≤ _
    rw [Metric.infDist_zero_of_mem (h.left_test h₁)]
    exact mul_nonneg (zero_le_one.trans hK) (by positivity)
  apply (Metric.infDist_le_dist_of_mem (h.right_test h₂)).trans
  rw [← parameter_change]
  exact he _ (h.in_box h.left) _ (h.in_box h.right)

end
end StructureCompetition.SignedGluing

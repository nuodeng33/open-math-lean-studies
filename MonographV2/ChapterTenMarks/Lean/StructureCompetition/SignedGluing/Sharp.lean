module

public import StructureCompetition.SignedGluing.Radial

/-!
# Joint sharpness at both scales, including zero residue

SIGNED-GLUING.md §3. The targets stay in a fixed compact domain.
The two five-gate tests, the common-prefix cost and the unrestricted
simultaneous six-gate cost have two-sided estimates with one constant.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

theorem signed_sharp :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ δ > (0:ℝ), ∀ η e : ℝ, 0 < e → |η|+e < δ →
      let x := sharpExample η e
      x ∈ exampleBox ∧
      (∀ i, TestPoint (examplePrefix η) (trials x i)) ∧
      residue (examplePrefix η) = η ∧
      SharpAt K e (e/√(|η|+e)) x := by
  obtain ⟨K,hK,δ,hδ,hh⟩ := sharp_family
  refine ⟨K,hK,min (δ^2) ((1/4)^2),by positivity,?_⟩
  intro η e he h
  have ht : radius η e < δ := lt_of_pow_lt_pow_left₀ 2 hδ.le
    ((radial_sq η he).trans_lt (lt_min_iff.mp h).1)
  have hm : radius η e < 1/4 := lt_of_pow_lt_pow_left₀ 2 (by norm_num)
    ((radial_sq η he).trans_lt (lt_min_iff.mp h).2)
  have hs : Small (radius η e) (leftScale η e) (endpointSign η) :=
    ⟨radial_pos η he,hm.le,scale_bound_left η he,(endpoint_abs _).le⟩
  have hx : sharpExample η e ∈ exampleBox := hs.in_box hs.left
  have hw := trials_weak hx
  rw [left_residue η he] at hw
  obtain ⟨ha,hb⟩ := scale_side η he
  have hy := hh _ _ _ hs ht hb ha
  rw [(scale_gap η he).1,(scale_gap η he).2] at hy
  exact ⟨hx,hw,example_eta η,hy⟩

theorem sharp_domain :
    IsCompact testBox ∧ (∀ x ∈ testBox, domain x) ∧
      ∃ K : ℝ, 1 ≤ K ∧ ∃ δ > (0:ℝ), ∀ η e : ℝ, 0 < e → |η|+e < δ →
        (∀ i, trials (sharpExample η e) i ∈ testBox) ∧
        SharpAt K e (e/√(|η|+e)) (sharpExample η e) := by
  obtain ⟨K,hK,δ,hδ,h⟩ := signed_sharp
  exact ⟨test_compact,test_domain,K,hK,δ,hδ,fun η e he hm => ⟨trials_box (h η e he hm).1,
    (h η e he hm).2.2.2⟩⟩

end
end StructureCompetition.SignedGluing

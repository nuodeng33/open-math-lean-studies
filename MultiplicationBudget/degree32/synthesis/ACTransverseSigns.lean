import Mathlib.Tactic
import Mathlib.Topology.Constructions.SumProd

namespace MF25.ACTransverseSigns

open Set Topology

theorem signed_point (u : Set ℝ) (hu : u ∈ 𝓝 (0 : ℝ)) (a : ℝ) (ha : a ≠ 0) :
    ∃ y ∈ u, 0 < a * y := by
  obtain ⟨l, r, ⟨hl, hr⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hu
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · obtain ⟨y, hly, hy⟩ := exists_between hl
    exact ⟨y, hsub ⟨hly, hy.trans hr⟩, mul_pos_of_neg_of_neg hneg hy⟩
  · obtain ⟨y, hy, hyr⟩ := exists_between hr
    exact ⟨y, hsub ⟨hl.trans hy, hyr⟩, mul_pos hpos hy⟩

/-- A neighborhood in the joint image realizes every strict sign pattern.
No topology on the source is needed once the image hypothesis is given. -/
theorem all_signs {X : Type*} (f g : X → ℝ) (s : Set X)
    (hs : (fun x => (f x, g x)) '' s ∈ 𝓝 (0 : ℝ × ℝ))
    (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ x ∈ s, 0 < a * f x ∧ 0 < b * g x := by
  obtain ⟨u, hu, v, hv, hsub⟩ := mem_nhds_prod_iff.mp hs
  obtain ⟨y, hy, hay⟩ := signed_point u hu a ha
  obtain ⟨z, hz, hbz⟩ := signed_point v hv b hb
  obtain ⟨x, hx, he⟩ := hsub (show (y, z) ∈ u ×ˢ v from ⟨hy, hz⟩)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  exact ⟨x, hx, hay, hbz⟩

theorem eliminate_r {R : Type*} [CommRing R] (k h U V R14 R13 x r : R)
    (h14 : R14 + U*x = h*r) (h13 : R13 + V*x = k*r) :
    (k*U - h*V)*x = h*R13 - k*R14 := by
  linear_combination k * h14 - h * h13

#print axioms signed_point
#print axioms all_signs
#print axioms eliminate_r

end MF25.ACTransverseSigns

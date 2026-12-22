module

public import StructureCompetition.PencilSelection.Program

/-!
# Persistence of a simple affine crossing

This real argument will be used after changes of coordinates in
PARALLEL-REPAIR.md §1 and §3 and TWO-MARK-PROJECTION.md §5.
The predicate records all open guards needed for reconstruction.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Filter Topology Set
noncomputable section

variable {f : ℝ × ℝ → ℝ} {r m b : ℝ} {G : ℝ × ℝ → Prop}

theorem persistent_crossing (hm : m ≠ 0) (hr : m*r+b = 0)
    (ha : ∀ y, f (0,y) = m*y+b)
    (hc : ∀ᶠ p in 𝓝 ((0:ℝ),r), ContinuousAt f p)
    (hg : ∀ᶠ p in 𝓝 ((0:ℝ),r), G p) :
    ∀ᶠ x in 𝓝 (0:ℝ), ∃ y, f (x,y) = 0 ∧ G (x,y) := by
  have hs := hc.and hg
  rw [nhds_prod_eq,eventually_prod_iff] at hs
  obtain ⟨A,hA,B,hB,h⟩ := hs
  obtain ⟨l,u,⟨hl,hu⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hB
  obtain ⟨v,hlv,hvr⟩ := exists_between hl
  obtain ⟨w,hrw,hwu⟩ := exists_between hu
  have hvw := hvr.trans hrw
  have hi {y : ℝ} (hy : y ∈ Icc v w) : B y :=
    hs ⟨hlv.trans_le hy.1,hy.2.trans_lt hwu⟩
  have hy {y : ℝ} (hmem : y ∈ Icc v w) :
      ContinuousAt (fun x => f (x,y)) (0:ℝ) :=
    (h hA.self_of_nhds (hi hmem)).1.comp (f := fun x => (x,y))
      (continuousAt_id.prodMk_nhds continuousAt_const)
  have hz : f (0,v) * f (0,w) < 0 := by
    rw [ha,ha,show m*v+b = m*(v-r) by linarith,show m*w+b = m*(w-r) by linarith,
      show m*(v-r)*(m*(w-r)) = m^2 * ((v-r)*(w-r)) by ring]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hm)
      (mul_neg_of_neg_of_pos (sub_neg.mpr hvr) (sub_pos.mpr hrw))
  have hp : ∀ᶠ x in 𝓝 (0:ℝ), f (x,v) * f (x,w) < 0 :=
    ((hy (left_mem_Icc.mpr hvw.le)).mul (hy (right_mem_Icc.mpr hvw.le))).eventually_lt
      continuousAt_const hz
  filter_upwards [hA,hp] with x hx hneg
  have hcont : ContinuousOn (fun y => f (x,y)) (Icc v w) := by
    intro y hmem
    have hcy : ContinuousAt (fun z => f (x,z)) y :=
      (h hx (hi hmem)).1.comp (continuousAt_const.prodMk_nhds continuousAt_id)
    exact hcy.continuousWithinAt
  have he : (0:ℝ) ∈ (fun y => f (x,y)) '' Icc v w := by
    rcases mul_neg_iff.mp hneg with h | h
    · exact intermediate_value_Icc' hvw.le hcont ⟨h.2.le,h.1.le⟩
    exact intermediate_value_Icc hvw.le hcont ⟨h.1.le,h.2.le⟩
  obtain ⟨y,hy,he⟩ := he
  exact ⟨y,he,(h hx (hi hy)).2⟩

theorem positive_crossing (hm : m ≠ 0) (hr : m*r+b = 0)
    (ha : ∀ y, f (0,y) = m*y+b)
    (hc : ∀ᶠ p in 𝓝 ((0:ℝ),r), ContinuousAt f p)
    (hg : ∀ᶠ p in 𝓝 ((0:ℝ),r), G p) :
    ∃ x > (0:ℝ), ∃ y, f (x,y) = 0 ∧ G (x,y) :=
  ((frequently_gt_nhds _).and_eventually (persistent_crossing hm hr ha hc hg)).exists

end
end StructureCompetition.PencilSelection

module

public import StructureCompetition.Physical45.Bounds

/-! NIL-PHYSICAL-44. Replace a neighborhood in the limiting table by one ordinary direction ball and a common signed punctured interval. -/
@[expose] public section
namespace StructureCompetition.Physical45
open Polynomial IsolatedGaps Topology Filter Set Metric
open scoped Polynomial
noncomputable section

namespace Center
variable (y : Center)

def ordinaryPair (P : Ambient) (r : ℝ) :=
  (y.scale P r,active y.a y.b y.c (y.scale P r) (y.normalize P r))

def Valid (P : Ambient) (r B : ℝ) (s : Set (ℝ × Active)) :=
  y.Good P r B ∧ y.scale P r ≠ 0 ∧ y.ordinaryPair P r ∈ s

theorem common_radius {P : Ambient} (hp : y.direction P 9 ≠ 0)
    {s : Set (ℝ × Active)} (hs : s ∈ 𝓝 (0,nil (y.limiting P))) :
    ∃ ε ρ B : ℝ, 0 < ε ∧ 0 < ρ ∧ 0 < B ∧
      ∀ Q ∈ ball P ε, ∀ r : ℝ, 0 < |r| → |r| < ρ → y.Valid Q r B s := by
  obtain ⟨B,hb,hg⟩ := y.good_near hp
  have ht := (y.scale_continuous.continuousAt (x := (P,0))).prodMk (y.lifted_continuous hp)
  have hh : ∀ᶠ z : Data in 𝓝 (P,0), (y.scale z.1 z.2,y.lifted z.1 z.2) ∈ s := by
    apply ht.preimage_mem_nhds
    simpa only [scale_zero,lifted_zero]
  have both := hg.and hh
  obtain ⟨δ,hδ,sub⟩ := Metric.mem_nhds_iff.mp both
  refine ⟨δ,δ,B,hδ,hδ,hb,?_⟩
  intro Q hq r hr le
  have hz : (Q,r) ∈ ball (P,(0:ℝ)) δ := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero]
    exact ⟨hq,le⟩
  obtain ⟨h,h'⟩ := sub hz
  have ne := abs_pos.mp hr
  refine ⟨h,y.scale_ne h.regular ne,?_⟩
  rw [ordinaryPair,y.lifted_eq h.regular ne h.leading]
  exact h'

theorem prescribed_ball {w : Cubic} (hw : w 9 = 4) {u : ℝ} (hu : u ≠ 0)
    {s : Set (ℝ × Active)} (hs : s ∈ 𝓝 (0,nil w)) :
    ∃ ε ρ B : ℝ, 0 < ε ∧ 0 < ρ ∧ 0 < B ∧
      ∀ Q ∈ ball (y.put (u • w)) ε, ∀ r : ℝ, 0 < |r| → |r| < ρ → y.Valid Q r B s := by
  obtain ⟨h₁,h₂⟩ := y.limiting_put hw hu
  exact y.common_radius h₁ (h₂.symm ▸ hs)

end Center

end
end StructureCompetition.Physical45

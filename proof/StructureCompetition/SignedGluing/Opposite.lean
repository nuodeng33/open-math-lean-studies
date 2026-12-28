module

public import StructureCompetition.SignedGluing.Conflict

/-!
# The opposite-sign example excludes all alternative positions

FIVE-JOINT.md §4. The exclusion takes place in an open neighborhood
of the entire panel. The reference pencil has two prescribed roots but
the approximating six-gate readouts need not mark those roots.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

theorem opposite_near {z : Panel} (h : TwoRoots z)
    (hd : 0 < denominator (arcRows z (-1))) (he : 0 < denominator (arcRows z 1))
    (hf : 0 < (value z (-1)).2) (hg : (value z 1).2 < 0) :
    ∀ᶠ w in 𝓝 z, ¬ TwoOrLow w := by
  obtain ⟨_,_,hl,h₁⟩ := h.left.signed_near hd
    (show 0 < 1*(value z (-1)).2 by rwa [one_mul])
  obtain ⟨_,_,hr,h₂⟩ := h.right.signed_near he
    (show 0 < -1*(value z 1).2 by rwa [neg_one_mul,neg_pos])
  have hc : Continuous (fun p : Panel => p.1.2.2) := by fun_prop
  filter_upwards [h.sides hl hr,hc.continuousAt.eventually_ne h.nonzero,
    Metric.ball_mem_nhds z hl.positive,Metric.ball_mem_nhds z hr.positive] with w hw hp ha hb
  intro hm
  obtain ⟨t,u,ht,hu,hv,hy⟩ := hw hm
  have eq := invariant_same ht hu hp (hl.den _ ha t hv) (hr.den _ hb u hy)
  have h₃ := h₁ _ ha t hv ht
  have h₄ := h₂ _ hb u hy hu
  rw [one_mul,eq] at h₃
  rw [neg_one_mul,neg_pos] at h₄
  exact h₃.not_gt h₄

def oppositeParams : Params := (0,0,0,0,1)

theorem opposite_panel : ∀ᶠ w in 𝓝 (referencePanel 0 1), ¬ TwoOrLow w := by
  apply opposite_near (reference_two (by norm_num) (by norm_num)) <;>
    rw [referencePanel,example_panel] <;>
    norm_num [value,factors,ratio,denominator,residual,arcRows]

theorem opposite_joint : 0 < jointError oppositeParams := by
  let x := examplePair oppositeParams
  have hw := example_weak base_h 0 0 0 1
  obtain ⟨L,hl⟩ := retract_exists base_h
  obtain ⟨hu,hb⟩ := hw.read base_h
  have hi : IsUnit (compression L (examplePrefix 0)) := by rw [hl];exact isUnit_one
  have hx : readPanel L x = referencePanel 0 1 :=
    hw.panel_eq base_h hi (a:=upperData 0 0) (b:=lowerData 0 0 1) rfl rfl
  have hc : ContinuousAt (readPanel L) x := (hu.panel_smooth (L:=L) (by rwa [hb])).continuousAt
  have hno : ∀ᶠ z in 𝓝 x, ¬ TwoOrLow (readPanel L z) :=
    hc.tendsto.eventually (by rw [hx];exact opposite_panel)
  have hout : ∀ᶠ z in 𝓝 x, z ∉ jointImage := by
    filter_upwards [hno,hw.local_pair base_h (base_guards 0 1) hl] with z hz ha
    exact fun h => hz (ha h).two_or_low
  exact (Metric.infDist_pos_iff_notMem_closure joint_nonempty).mp
    (fun h => (mem_closure_iff_frequently.mp h) hout)

end
end StructureCompetition.SignedGluing

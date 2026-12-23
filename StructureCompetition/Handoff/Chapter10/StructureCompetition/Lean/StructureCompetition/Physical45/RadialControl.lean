module

public import StructureCompetition.Physical45.RadialBoxes

/-! Uniform gate weights depend only on the compact set used to count roots. -/
@[expose] public section
namespace StructureCompetition.Physical45.Radial
open Set Filter Topology Transition45
noncomputable section

open Weights

variable {y : Center} {K U : Set Normal} {w : Cubic} {m n : ℕ} {z : Fin n → Normal}

lemma BoxList.confined (h : BoxList y K w z) :
    ∃ C : Set Marks45.Chart, IsCompact C ∧ (∀ x ∈ C, Marks45.Strict x) ∧
      safe y K C ∈ 𝓝 ((0:ℝ),nil w) := by
  obtain ⟨C,hC,hi,sub⟩ := exists_compact_between
    (finite_range (chart ∘ z)).isCompact strict_open
    (by rintro _ ⟨i,rfl⟩;exact h.legal i)
  refine ⟨C,hC,fun _ hx => sub hx,?_⟩
  let f := y.physicalMap chart
  have hc : Continuous (residual f) :=
    (y.path_smooth.continuous.comp (continuous_fst.fst.prodMk continuous_snd)).sub continuous_fst.snd
  have near : ∀ᶠ d in 𝓝 ((0:ℝ),nil w), ∀ x ∈ K, residual f (d,x) = 0 → chart x ∈ C := by
    refine compact_fiber (R := fun _ x => chart x ∈ C) h.compact (fun _ _ => hc.continuousAt) ?_
    intro x hx he
    obtain ⟨i,rfl⟩ := h.complete x hx ((residual_iff _).mp he)
    have hs : Continuous (fun q : (ℝ × Active) × Normal => chart q.2) :=
      chart_smooth.continuous.comp continuous_snd
    have hm : chart (z i) ∈ interior C := hi ⟨i,rfl⟩
    exact (hs.continuousAt.eventually (mem_interior_iff_mem_nhds.mp hm)).mono
      fun _ ok _ => ok
  exact near.mono fun _ hd x hx he => hd x hx ((residual_iff _).mpr he)

lemma BoxList.control {δ ε : ℝ} (h : BoxList y K w z) (hn : 3 ≤ n)
    (sub : U ⊆ K) (hδ : 0 < δ) (hε : 0 < ε)
    (hs : y.scenario chart U K m n δ ε ∈ 𝓝 (0,nil w)) :
    ∃ s ∈ 𝓝 ((0:ℝ),nil w), Controlled y U K m n δ ε s := by
  obtain ⟨C,hC,legal,near⟩ := h.confined
  refine ⟨_,inter_mem hs near,fun B => ?_⟩
  obtain ⟨A,hA,all⟩ := every_root y B K hC legal
  obtain ⟨d,hd,di⟩ := separated y B hδ
  obtain ⟨e,he,de⟩ := separated y B hε
  refine ⟨A,d,e,hA,hd,he,fun P r hr v => ?_⟩
  have boxes := y.both_boxes chart ⟨v.1,v.2.1,v.2.2.1⟩ hn
  have out := all P r v.1 hr v.2.2.2
  have inside := out.mono sub le_rfl
  exact ⟨boxes,inside,out,di _ _ _ _ _ v.1 boxes.first inside,de _ _ _ _ _ v.1 boxes.second out⟩

end
end StructureCompetition.Physical45.Radial

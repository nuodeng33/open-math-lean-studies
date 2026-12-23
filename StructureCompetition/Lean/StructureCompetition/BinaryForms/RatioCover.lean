module

public import StructureCompetition.BinaryForms.RatioImplicit
public import Mathlib.Topology.Homotopy.Lifting

/-! Compactness and local projection charts give an unbranched covering of the open disk. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

open Metric
variable {d : ℕ} {H : ℂ[X]}

theorem local_projection {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set X} {f : X → Y} (ho : IsOpen S) (hc : Continuous f)
    (hi : ∀ p∈S, ∃ U∈𝓝 p, Set.InjOn f U)
    (hh : ∀ p∈S, ∀ W∈𝓝 p, f '' W∈𝓝 (f p)) :
    IsLocalHomeomorphOn f S := by
  rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
  intro p hp
  obtain ⟨U,hu,hi'⟩ := hi p hp
  obtain ⟨V,hv,hV,hp'⟩ := mem_nhds_iff.mp (inter_mem hu (ho.mem_nhds hp))
  refine ⟨V,hV.mem_nhds hp',isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨hc.comp continuous_subtypeVal,injOn_iff_injective.mp
      (hi'.mono (hv.trans inter_subset_left)),?_⟩⟩
  intro W hw
  change IsOpen ((f ∘ (Subtype.val : V → X)) '' W)
  rw [image_comp,isOpen_iff_mem_nhds]
  rintro _ ⟨x,⟨y,hy,rfl⟩,rfl⟩
  exact hh y.val (hv y.property).2 _
    ((hV.isOpenMap_subtypeVal _ hw).mem_nhds (mem_image_of_mem _ hy))

def ratioProj (d : ℕ) (H : ℂ[X]) (p : ratioGraph d H) := p.val.1

theorem DiskData.local_ratio (h : DiskData d H) (p : ratioGraph d H)
    (hp : ‖p.val.1‖<1) :
    ∃ B, LocalRatio d H p.val.1 p.val.2 B :=
  BinaryForms.local_ratio h.positive p.property.2.2
    (h.regular _ (h.inside hp p.property.2.2 p.property.2.1))

theorem DiskData.proj_injective (h : DiskData d H) (p : ratioGraph d H)
    (hp : ‖p.val.1‖<1) : ∃ U∈𝓝 p, Set.InjOn (ratioProj d H) U := by
  obtain ⟨B,hb⟩ := h.local_ratio p hp
  have hh : ∀ᶠ z : ratioGraph d H in 𝓝 p, B z.val.1=z.val.2 := by
    filter_upwards [(continuous_subtypeVal.tendsto p).eventually hb.unique] with z hz
    exact hz z.property.2.2
  refine ⟨{z | B z.val.1=z.val.2},hh,?_⟩
  intro x hx y hy he
  exact Subtype.ext (Prod.ext he ((Eq.symm hx).trans ((congrArg B he).trans hy)))

theorem DiskData.proj_open (h : DiskData d H) (p : ratioGraph d H)
    (hp : ‖p.val.1‖<1) (W : Set (ratioGraph d H)) (hw : W∈𝓝 p) :
    ratioProj d H '' W∈𝓝 (ratioProj d H p) := by
  obtain ⟨B,hb⟩ := h.local_ratio p hp
  have hh : Tendsto (fun q => (q,B q)) (𝓝 p.val.1) (𝓝 p.val) :=
    tendsto_id.prodMk_nhds (show Tendsto B (𝓝 p.val.1) (𝓝 p.val.2) from
      hb.value ▸ hb.diff.continuousAt)
  rw [IsEmbedding.subtypeVal.toIsInducing.nhds_eq_comap,mem_comap] at hw
  obtain ⟨V,hv,hsub⟩ := hw
  have hs := h.inside hp p.property.2.2 p.property.2.1
  have ha : ∀ᶠ u : ℂ × ℂ in 𝓝 p.val, ‖u.1‖<1 ∧ ‖u.1*u.2‖<1 :=
    (continuous_fst.norm.continuousAt.eventually (gt_mem_nhds hp)).and
      ((continuous_fst.mul continuous_snd).norm.continuousAt.eventually (gt_mem_nhds hs))
  change ∀ᶠ q in 𝓝 p.val.1, q∈ratioProj d H '' W
  filter_upwards [hh hv,hh.eventually ha,hb.root] with q hq hv' he
  exact ⟨⟨(q,B q),hv'.1.le,hv'.2.le,he⟩,hsub hq,rfl⟩

theorem DiskData.covering (h : DiskData d H) :
    IsCoveringMapOn (ratioProj d H) (ball 0 1) := by
  let _ := isCompact_iff_compactSpace.mp (ratio_compact h.positive H)
  have hc : Continuous (ratioProj d H) := continuous_fst.comp continuous_subtypeVal
  apply IsCoveringMapOn.of_isLocalHomeomorphOn hc
  apply local_projection (isOpen_ball.preimage hc) hc
  · intro p hp
    exact h.proj_injective p (by simpa only [mem_preimage,mem_ball,dist_zero_right,ratioProj] using hp)
  intro p hp
  exact h.proj_open p (by simpa only [mem_preimage,mem_ball,dist_zero_right,ratioProj] using hp)

end
end StructureCompetition.BinaryForms

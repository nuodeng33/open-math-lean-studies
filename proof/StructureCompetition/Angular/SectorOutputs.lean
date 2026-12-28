module

public import StructureCompetition.Angular.ClosedArcs

/-! Closed output sets of angular sectors via continuous polar coordinates. -/

@[expose] public section

namespace StructureCompetition.Angular
open Filter Topology Set
noncomputable section

open Real

variable {d : ℕ} {f : ℂ → ℂ} {φ : ℝ → ℝ} {ν : ℤ} {t s : ℝ}

variable {a b : ℝ}

def sweepImage (φ : ℝ → ℝ) (v : ℝ × ℝ) := v.1 • ray (φ v.2)

theorem MapData.sector_image (h : MapData d f φ ν) (a b : ℝ) :
    f '' sector a b=sweepImage φ '' (Ioi 0 ×ˢ Ioo a b) := by
  ext z
  constructor
  · rintro ⟨_,⟨t,ht,r,hr,rfl⟩,rfl⟩
    have hv := h.output (positive_directed hr t)
    exact ⟨(‖f (r • ray t)‖,t),⟨norm_pos_iff.mpr (h.nonzero (ray_scale_ne hr t)),ht⟩,
      Eq.symm hv⟩
  rintro ⟨⟨r,t⟩,⟨hr,ht⟩,rfl⟩
  have hh : 0<r := hr
  have hp : 0<liftRadius d f t r := by
    have := norm_pos_iff.mpr (h.regular t)
    unfold liftRadius
    positivity
  exact ⟨_,mem_rays ht hp,h.realize h.form h.degree t hh.le⟩

theorem sweep_image_closed (φ : ℝ → ℝ) (a b : ℝ) :
    sweepImage φ '' (Ici 0 ×ˢ Icc a b)=coneOver (φ '' Icc a b) := by
  ext z
  constructor
  · rintro ⟨⟨r,t⟩,⟨hr,ht⟩,rfl⟩
    exact ⟨_,⟨t,ht,rfl⟩,r,hr,rfl⟩
  rintro ⟨_,⟨t,ht,rfl⟩,r,hr,rfl⟩
  exact ⟨(r,t),⟨hr,ht⟩,rfl⟩

theorem MapData.sector_closure (h : MapData d f φ ν) (hab : a<b) :
    closure (f '' sector a b)=coneOver (φ '' Icc a b) := by
  rw [h.sector_image]
  have hc : Continuous (sweepImage φ) :=
    continuous_fst.smul (ray_continuous.comp (h.continuous.comp continuous_snd))
  have hh : IsClosed (coneOver (φ '' Icc a b)) :=
    cone_closed (isCompact_Icc.image h.continuous) ⟨φ a,a,⟨le_rfl,hab.le⟩,rfl⟩
  rw [←sweep_image_closed] at hh ⊢
  have he : closure (Ioi (0:ℝ) ×ˢ Ioo a b)=Ici 0 ×ˢ Icc a b := by
    rw [closure_prod_eq,closure_Ioi,closure_Ioo hab.ne]
  rw [←he] at hh ⊢
  exact Set.Subset.antisymm (closure_minimal (image_mono subset_closure) hh)
    (image_closure_subset_closure_image hc)

theorem MapData.monotone_arc (h : MapData d f φ ν) (hs : MonotonePiece φ a b) :
    closure (f '' sector a b)=arcCone (min (φ a) (φ b)) (max (φ a) (φ b)) := by
  rw [h.sector_closure hs.1,hs.image h.continuous,arcCone]

theorem MapData.full_sector (h : MapData d f φ ν) (hs : MonotonePiece φ a b) :
    closure (f '' sector a b)=univ ↔ 2*π≤ |φ b-φ a| := by
  rw [h.monotone_arc hs,arc_full_iff,max_sub_min_eq_abs,abs_sub_comm]

end
end StructureCompetition.Angular

module

public import StructureCompetition.Angular.Equivalence

/-! A full angular piece gives one component covering the plane. At the threshold, all components missing a ray is equivalent to short maximal pieces. -/

@[expose] public section

namespace StructureCompetition.Angular
open Filter Topology Set
noncomputable section

open Real

variable {d : ℕ} {f : ℂ → ℂ} {φ : ℝ → ℝ} {ν : ℤ} {t s : ℝ}

variable {a b : ℝ}

def ShortPieces (φ : ℝ → ℝ) := ∀ a b, MaximalPiece φ a b → |φ b-φ a|<2*π

theorem MapData.monotone_sector (h : MapData d f φ ν) (hs : MonotonePiece φ a b) :
    sector a b⊆stableCore f := by
  rintro _ ⟨t,ht,r,hr,rfl⟩
  exact (h.off_vertex (ray_scale_ne hr t)).1.mpr
    (h.lift_open (ray_scale_ne hr t) (positive_directed hr t)
      ((crossing_iff h.continuous).mpr (hs.sweeps.2 t ht)))

theorem MapData.long_piece (h : MapData d f φ ν) (hs : MonotonePiece φ a b)
    (hl : 2*π≤ |φ b-φ a|) : ∃ c, closure (f '' stableComponentSet f c)=univ := by
  obtain ⟨c,hc,_⟩ := connected_subset_stableCore_subset_component f
    (sector_connected hs.1) (h.monotone_sector hs)
  exact ⟨c,eq_univ_of_univ_subset (((h.full_sector hs).mpr hl).symm.subset.trans
    (closure_mono (image_mono hc)))⟩

theorem MapData.some_full (h : MapData d f φ ν) (he : ¬(AtThreshold φ ν ∧ ShortPieces φ)) :
    ∃ c, closure (f '' stableComponentSet f c)=univ := by
  by_cases ht : AtThreshold φ ν
  · have hn : ¬ShortPieces φ := fun h => he ⟨ht,h⟩
    unfold ShortPieces at hn
    push Not at hn
    obtain ⟨a,b,hm,hl⟩ := hn
    exact h.long_piece hm.1 hl
  obtain ⟨c,_,hc⟩ := (h.form.homogeneous h.degree).one_component (h.vertex_criterion.mpr ht)
  exact ⟨c,by rw [hc,h.onto.range_eq,closure_univ,closure_univ]⟩

theorem MapData.each_misses (h : MapData d f φ ν) (he : AtThreshold φ ν) (hs : ShortPieces φ)
    (c : ConnectedComponents (stableCore f)) :
    ∃ t, ∀ r : ℝ, 0<r → r • ray t∉closure (f '' stableComponentSet f c) := by
  obtain ⟨rfl,hv⟩ := he
  obtain ⟨x,hx⟩ := h.extremes.1
  obtain ⟨e,hh⟩ := h.sector_equiv hv hx
  obtain ⟨q,rfl⟩ := e.surjective c
  have hm := h.piece_maximal q
  let a := min (φ q.val.1) (φ q.val.2)
  let b := max (φ q.val.1) (φ q.val.2)
  have hl : b-a<2*π := by
    rw [show b-a= |φ q.val.2-φ q.val.1| by
      unfold a b;rw [max_sub_min_eq_abs,abs_sub_comm]]
    exact hs _ _ hm
  refine ⟨(a+b)/2+π,fun r hr => ?_⟩
  rw [←hh q,piece,h.monotone_arc hm.1]
  intro hit
  have ht := cone_scale hit (inv_pos.mpr hr).le
  rw [inv_smul_smul₀ hr.ne'] at ht
  exact omitted_midpoint hl (cone_ray.mp ht)

end
end StructureCompetition.Angular

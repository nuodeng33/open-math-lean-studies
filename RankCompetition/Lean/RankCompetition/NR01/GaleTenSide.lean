module

public import RankCompetition.NR01.GaleTenMarks

/-!
# A side lift along a single pivot
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Ten

open Slice Gon

namespace Scene

variable {n : ℕ} [NeZero n] (C : Scene n) {x y : C.Pt} {i j k : Label}

/-- Original columns can witness a side even when the pivot was not marked. -/
structure Ray (C : Scene n) (x : C.Pt) (i : Label) (a : Fin n) (z : Ambient) : Prop where
  mem : z ∈ C.p.space
  nn : ∀ j, 0 ≤ z j
  mass : C.p.mass z = 1
  atRoot : C.p.project z = root a
  pos : 0 < z i
  keep : ∀ j ∈ active x.val, j ≠ i → z j = 0
  exactTag : C.pivot x i ∈ C.marked → C.tag (C.pivot x i) = a

theorem marked_ray (hx : x ∈ C.marked) (hi : i ∈ active x.val)
    (hy : C.pivot x i ∈ C.marked) :
    C.Ray x i (C.tag (C.pivot x i)) (C.old (C.pivot x i)) :=
  ⟨C.old_mem _,C.old_nn _,C.old_mass _,C.eq_root hy,C.step_pos hx hi hy,
    fun _ hj h => C.old_zero (C.keep hi hj h),fun _ => rfl⟩

variable {a : Fin n}

theorem hit (hx : x ∈ C.marked) (hs : C.Stable x) (ha : nextTo (C.tag x) a)
    (hi : i ∈ active x.val) (hh : C.p.H a i ≠ 0) (hy : C.pivot x i ∈ C.marked) :
    C.tag (C.pivot x i) = a := by
  obtain ⟨e,he,hf,_,ends⟩ := C.side_ends ha
  have hrow := C.row_sub hx hs he
  have hr : C.p.rowLabels e ⊆ active (C.pivot x i).val := by
    intro j hj
    refine C.keep hi (hrow hj) ?_
    rintro rfl
    have hy' : C.p.image (C.p.H a) e.rev = 0 := by
      rw [C.p.image_H,column,← rev_entry,Fin.rev_rev,hf]
    exact mul_ne_zero (mem_filter.mp hj).2 hh (C.p.image_vanish (C.p.h_nn _) hy' _)
  exact (ends _ (C.row_zero hy hr)).resolve_left
    (fun h => (C.edge hi).ne (C.tag_inj hx hy h.symm))

theorem side (hx : x ∈ C.marked) (hs : C.Stable x) (hl : (C.lost x).card ≤ 1)
    (ha : nextTo (C.tag x) a) :
    ∃ i ∈ active x.val, ∃ z, C.Ray x i a z := by
  have hp : ∃ i ∈ active x.val, C.p.H a i ≠ 0 := by
    by_contra! h
    have eq : C.p.H a = C.old x :=
      x.property.2.unique (C.p.H_feasible C.three a).1 (C.feasible x).1
        (fun j hj => (h j hj).trans (C.old_zero hj).symm)
    obtain ⟨_,_,_,hne,_⟩ := C.side_ends ha
    apply hne
    apply root_inj n
    rw [← C.eq_root hx,← eq,Pair.project,LinearMap.comp_apply,C.p.image_H,point_column C.three]
  obtain ⟨i,hi,hh⟩ := hp
  by_cases he : ∃ j ∈ active x.val, C.p.H a j ≠ 0 ∧ C.pivot x j ∈ C.marked
  · obtain ⟨j,hj,hz,hm⟩ := he
    exact ⟨j,hj,_,(C.hit hx hs ha hj hz hm) ▸ C.marked_ray hx hj hm⟩
  push Not at he
  have missing (j : Label) (hj : j ∈ active x.val) (hz : C.p.H a j ≠ 0) :
      C.pivot x j ∈ C.lost x :=
    mem_sdiff.mpr ⟨mem_neighbors.mpr (C.edge hj),he j hj hz⟩
  refine ⟨i,hi,C.p.H a,C.p.H_mem _,C.p.h_nn _,C.p.mass_H C.three _,?_,
    (C.p.h_nn _ _).lt_of_ne (Ne.symm hh),?_,fun hm => (he i hi hh hm).elim⟩
  · rw [Pair.project,LinearMap.comp_apply,C.p.image_H,point_column C.three]
  intro j hj hjn
  by_contra h
  exact hjn (C.pivot_inj hj hi (card_le_one_iff.mp hl (missing _ hj h) (missing _ hi hh)))

end Scene

end RankCompetition.NR01.Odd.Ten

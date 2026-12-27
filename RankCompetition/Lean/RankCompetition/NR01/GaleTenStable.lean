module

public import RankCompetition.NR01.GaleTenPivots

/-!
# Extra zeros require two unmarked neighbors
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

/-- True when every pair of labels is active together somewhere. -/
def Pairs := ∀ i j : Label, ∃ z : C.Pt, i ∈ active z.val ∧ j ∈ active z.val

def Live := ∀ i : Label, ∃ z : C.Pt, i ∈ active z.val

def Stable (x : C.Pt) := active (C.old x) = active x.val

def lost (x : C.Pt) := neighbors x \ C.marked

def collapsed (x : C.Pt) := (neighbors x).filter fun z => C.old z = C.old x

theorem collapsed_sub (hx : x ∈ C.marked) : C.collapsed x ⊆ C.lost x := by
  intro z hz
  obtain ⟨hn,he⟩ := mem_filter.mp hz
  exact mem_sdiff.mpr ⟨hn,fun h => (mem_neighbors.mp hn).ne (C.old_inj hx h he.symm)⟩

theorem sum_steps (x y : C.Pt)
    (h : ∀ i ∈ active x.val, C.old (C.pivot x i) = C.old x → i ∈ active y.val) :
    y.val - x.val = ∑ i ∈ active x.val,
      (y.val i / C.old (C.pivot x i) i) • (C.old (C.pivot x i) - C.old x) := by
  apply sub_eq_zero.mp
  apply x.property.2
  · exact C.p.dir.sub_mem (diff_mem y.property.1.1 x.property.1.1)
      (C.p.dir.sum_mem fun _ _ => C.p.dir.smul_mem _ (diff_mem (C.feasible _).1 (C.feasible _).1))
  intro j hj
  rw [Pi.sub_apply,Pi.sub_apply,mem_active.mp hj,sub_zero,Finset.sum_apply,
    sum_eq_single_of_mem j hj]
  · rw [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,C.old_zero hj,sub_zero]
    by_cases he : C.old (C.pivot x j) = C.old x
    · rw [mem_active.mp (h j hj he),zero_div,zero_mul,sub_zero]
    rw [div_mul_cancel₀ _ (C.old_pivot_pos hj he).ne',sub_self]
  intro k hk hkj
  rw [Pi.smul_apply,Pi.sub_apply,C.old_zero (C.keep hk hj hkj.symm),
    C.old_zero hj,sub_self,smul_zero]

theorem escape {i : Label} (hi : i ∈ active (C.old x))
    (hu : i ∉ active x.val) (hy : i ∈ active y.val) :
    ∃ j ∈ active x.val, C.old (C.pivot x j) = C.old x ∧ j ∉ active y.val := by
  by_contra! hn
  have he := congrFun (C.sum_steps x y hn) i
  rw [Pi.sub_apply,mem_active.mp hy,Finset.sum_apply] at he
  have hp : 0 < x.val i := (x.property.1.2 i).lt_of_ne fun e => hu (mem_active.mpr e.symm)
  apply (sub_neg.mpr hp).not_ge
  rw [he]
  apply sum_nonneg
  intro k _
  rw [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,mem_active.mp hi,sub_zero]
  exact mul_nonneg (div_nonneg (y.property.1.2 _) (C.old_nn _ _)) (C.old_nn _ _)

theorem extra (hx : ¬C.Stable x) : ∃ i ∈ active (C.old x), i ∉ active x.val := by
  by_contra! h
  exact hx (Subset.antisymm (fun _ => h _) (C.retain x))

theorem live_stable (hL : C.Live) (hx : x ∈ C.marked)
    (h : ∀ i ∈ active x.val, C.pivot x i ∈ C.marked) : C.Stable x := by
  by_contra hn
  obtain ⟨i,hi,hu⟩ := C.extra hn
  obtain ⟨y,hy⟩ := hL i
  obtain ⟨j,hj,he,_⟩ := C.escape hi hu hy
  exact (C.edge hj).ne (C.old_inj hx (h j hj) he.symm)

theorem two_collapsed (hP : C.Pairs) (hn : ¬C.Stable x) :
    2 ≤ (C.collapsed x).card := by
  obtain ⟨i,hi,hu⟩ := C.extra hn
  obtain ⟨v,hv,_⟩ := hP i i
  obtain ⟨j,hj,he,_⟩ := C.escape hi hu hv
  obtain ⟨w,hw,hwj⟩ := hP i j
  obtain ⟨k,hk,hf,hkw⟩ := C.escape hi hu hw
  have hne : C.pivot x j ≠ C.pivot x k := fun e => hkw ((C.pivot_inj hj hk e) ▸ hwj)
  have hs : ({C.pivot x j,C.pivot x k} : Finset C.Pt) ⊆ C.collapsed x :=
    insert_subset (mem_filter.mpr ⟨mem_neighbors.mpr (C.edge hj),he⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_neighbors.mpr (C.edge hk),hf⟩))
  simpa only [card_insert_of_notMem (show C.pivot x j ∉ ({C.pivot x k} : Finset C.Pt)
    by simp [hne]),card_singleton] using card_le_card hs

theorem stable_of_one (hP : C.Pairs) (hx : x ∈ C.marked)
    (h : (C.lost x).card ≤ 1) : C.Stable x := by
  by_contra hn
  exact (by decide : ¬ (2 : ℕ) ≤ 1) ((C.two_collapsed hP hn).trans
    ((card_le_card (C.collapsed_sub hx)).trans h))

theorem unique_unstable (hP : C.Pairs)
    (hx : x ∈ C.marked) (hy : y ∈ C.marked)
    (h : ¬C.Stable x) (g : ¬C.Stable y) : x = y := by
  by_contra hne
  have hd : Disjoint (C.collapsed x) (C.collapsed y) := by
    rw [disjoint_left]
    intro z hz hz'
    exact hne (C.old_inj hx hy ((mem_filter.mp hz).2.symm.trans (mem_filter.mp hz').2))
  have hs : C.collapsed x ∪ C.collapsed y ⊆ C.markedᶜ := by
    intro z hz
    apply mem_compl.mpr
    rcases mem_union.mp hz with he|he
    · exact (mem_sdiff.mp (C.collapsed_sub hx he)).2
    exact (mem_sdiff.mp (C.collapsed_sub hy he)).2
  have hle := card_le_card hs
  rw [card_union_of_disjoint hd,card_compl,C.mark_card] at hle
  have := C.two_collapsed hP h
  have := C.two_collapsed hP g
  have := (C.generic.ten_count C.no_ray (Fintype.card_fin 10) C.dim).1
  have := C.large
  omega

end Scene

end RankCompetition.NR01.Odd.Ten

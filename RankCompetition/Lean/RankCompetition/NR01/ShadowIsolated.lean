module

public import RankCompetition.NR01.ShadowForkFar
public import RankCompetition.NR01.ShadowEars

/-!
# Disjointness of all triangular faces in a fully visible regular 42-gon
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Slice

variable {I : Type*} [Fintype I] {W : Submodule ℝ (I → ℝ)} {b : I → ℝ}

namespace FiveSlice

variable (F : FiveSlice W b) {x y : Points W b} {i j : I}

variable {n : ℕ} (M : Picture n W b) (C : Wheel W b) {k l : I}

theorem two_sides (h0 : C.num x = 0) :
    ∃ i ∈ active x.val, ∃ j ∈ active x.val,
      C.num (F.next x i) = 1 ∧ C.num (F.next x j) = 41 := by
  let y := C.index.symm 1
  let z := C.index.symm 41
  have hy : C.index y = 1 := C.index.apply_symm_apply _
  have hz : C.index z = 41 := C.index.apply_symm_apply _
  have hx : C.index x = 0 := Fin.ext h0
  have hxy := C.step F (show C.index y = C.index x + 1 by rw [hy,hx,zero_add])
  have hzx := C.step F (show C.index x = C.index z + 1 by rw [hz,hx]; decide)
  obtain ⟨a,ha,hna,hka⟩ := hxy
  obtain ⟨d,hd,hnd,hkd⟩ := hzx.reverse ((F.full.card _).trans (F.full.card _).symm)
  exact ⟨a,ha,d,hd,by rw [F.unique ha hna hka]; exact congrArg Fin.val hy,
    by rw [F.unique hd hnd hkd]; exact congrArg Fin.val hz⟩

theorem distinct_arms (h : F.Fork x i j) (d : F.Fork x k l)
    (hne : F.add x i ≠ F.add x k) :
    C.num (F.next x i) ≠ C.num (F.next x k) ∧ C.num (F.next x i) ≠ C.num (F.next x l) ∧
    C.num (F.next x j) ≠ C.num (F.next x k) ∧ C.num (F.next x j) ≠ C.num (F.next x l) := by
  have sep (r s : I) (hr : r ∈ active x.val) (hs : s ∈ active x.val)
      (hn : F.add x r ≠ F.add x s) : C.num (F.next x r) ≠ C.num (F.next x s) :=
    fun e => hn (congrArg (F.add x) (F.next_inj x hr hs (C.num_inj e)))
  exact ⟨sep _ _ h.left d.left hne,
    sep _ _ h.left d.right (by rw [← d.common]; exact hne),
    sep _ _ h.right d.left (by rw [← h.common]; exact hne),
    sep _ _ h.right d.right (by rw [← h.common,← d.common]; exact hne)⟩

theorem both_far (h : F.Fork x i j) (d : F.Fork x k l)
    (hne : F.add x i ≠ F.add x k) (h0 : C.num x = 0)
    (hf : Far (C.num (F.next x i)) (C.num (F.next x j)))
    (hg : Far (C.num (F.next x k)) (C.num (F.next x l))) : False := by
  obtain ⟨p,hp,q,hq,e1,e2⟩ := F.two_sides C h0
  obtain ⟨h1,h2,h3,h4⟩ := F.distinct_arms C h d hne
  let f (a : I) := C.num (F.next x a)
  have hmem {a : I} (ha : a ∈ active x.val) : f a ∈ (active x.val).image f := mem_image_of_mem _ ha
  have hs : ({f p,f q,f i,f j,f k,f l} : Finset ℕ) ⊆ (active x.val).image f :=
    insert_subset (hmem hp) (insert_subset (hmem hq) (insert_subset (hmem h.left)
      (insert_subset (hmem h.right) (insert_subset (hmem d.left)
        (singleton_subset_iff.mpr (hmem d.right))))))
  have hle := (card_le_card hs).trans card_image_le
  rw [F.full.card] at hle
  unfold f at hle
  unfold Far at hf hg
  simp only [e1,e2] at hle
  rw [card_insert_of_notMem (by simp only [mem_insert,mem_singleton]; omega),
    card_insert_of_notMem (by simp only [mem_insert,mem_singleton]; omega),
    card_insert_of_notMem (by simp only [mem_insert,mem_singleton]; omega),
    card_insert_of_notMem (by simp only [mem_insert,mem_singleton]; omega),
    card_insert_of_notMem (by simp only [mem_singleton]; omega),card_singleton] at hle
  omega

include M in
theorem opposite_arms (h : F.Fork x i j) (d : F.Fork x k l)
    (hne : F.add x i ≠ F.add x k) (h0 : C.num x = 0)
    (hi : C.num (F.next x i) = 1) (hj : C.num (F.next x j) = 2)
    (hk : C.num (F.next x k) = 40) (hl : C.num (F.next x l) = 41) : False := by
  have hne' : F.add x i ≠ F.add x l := by rw [← d.common]; exact hne
  have ha := F.arm_lower M C h d.right h0 hi hj hl
  have hb := F.arm_lower M C.back d.swap h.left
    (by rw [Wheel.num_back,h0]) (by rw [Wheel.num_back,hl])
    (by rw [Wheel.num_back,hk]) (by rw [Wheel.num_back,hi])
  rw [Wheel.num_back] at hb
  have hc := F.corner_order C h.left d.right hne' h0 hi (by omega)
  have := C.bound (F.next (F.next x l) i)
  omega

include M in
theorem no_two_forks (h : F.Fork x i j) (d : F.Fork x k l)
    (hne : F.add x i ≠ F.add x k) (h0 : C.num x = 0)
    (hL : C.num (F.next x i) < C.num (F.next x j))
    (hR : C.num (F.next x k) < C.num (F.next x l)) : False := by
  rcases F.shape M C h h0 hL with ha|ha <;>
    rcases F.shape M C d h0 hR with hb|hb
  · have := F.distinct_arms C h d hne
    unfold Close at ha hb
    by_cases h1 : C.num (F.next x i) = 1
    · exact F.opposite_arms M C h d hne h0 h1 (by omega) (by omega) (by omega)
    exact F.opposite_arms M C d h hne.symm h0 (by omega) (by omega) (by omega) (by omega)
  · exact F.close_far M C d h h0 hb ha hne.symm
  · exact F.close_far M C h d h0 ha hb hne
  exact F.both_far C h d hne h0 ha hb

theorem sort_fork (h : F.Fork x i j) :
    ∃ a d, F.Fork x a d ∧ F.add x a = F.add x i ∧ C.num (F.next x a) < C.num (F.next x d) := by
  have he : C.num (F.next x i) ≠ C.num (F.next x j) :=
    fun e => h.diff (F.next_inj x h.left h.right (C.num_inj e))
  rcases lt_or_gt_of_ne he with e|e
  · exact ⟨_,_,h,rfl,e⟩
  exact ⟨_,_,h.swap,h.common.symm,e⟩

include M C in
theorem isolated : F.Isolated := by
  intro v a ha c hc hac h1 k hk l hl hkl h2
  have p : F.Fork v a c := ⟨ha,hc,hac,h1⟩
  have q : F.Fork v k l := ⟨hk,hl,hkl,h2⟩
  by_contra! hne
  have he := F.third_entry M C p hk hne.1 hne.2
  let D := C.shift (C.index v)
  obtain ⟨u,w,hp,ep,hl'⟩ := F.sort_fork D p
  obtain ⟨r,s,hq,eq,hr'⟩ := F.sort_fork D q
  exact F.no_two_forks M D hp hq (by rw [ep,eq]; exact he.symm)
    (by simp [D,Wheel.num]) hl' hr'

end FiveSlice

end RankCompetition.NR01.Odd.Slice

module

public import RankCompetition.NR01.ShadowSplit

/-!
# Endpoint incidences of a split triangle
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Slice

variable {I : Type*} [Fintype I] {W : Submodule ℝ (I → ℝ)} {b : I → ℝ}

namespace Packet

variable {n : ℕ} (P : Packet W b) (M : Picture n W b) (F : FiveSlice W b)
  {i j k l : I}

variable (C : Wheel W b)

include M in
theorem narrow_gap (hnt : ¬P.touching C) (hi : i ∈ P.L) (hj : j ∈ P.L) (hl : l ∈ P.L)
    (h0 : C.num (P.v i) = 0) (h1 : 0 < C.num (P.v j)) (h2 : C.num (P.v j) < C.num (P.v l))
    (hk : k ∈ P.T)
    (hw : C.num (F.next (P.v i) k) < C.num (P.v j)) {r : I} (hr : r ∈ P.L) :
    0 < C.num (F.next (P.v r) k) ∧ C.num (F.next (P.v r) k) < C.num (P.v j) := by
  have hne (s : I) (hs : s ∈ P.L) := C.num_inj.ne (P.outside_center F hr hk hs)
  have hle := P.gap_over M F C hnt hi hj hl h0 h1 h2 hk hw (z := F.next (P.v r) k)
    (fun _ h => F.keeps (P.trans_active hr hk) (P.trans_active hr (mem_erase.mp h).2)
      (mem_erase.mp h).1) (P.outside_center F hr hk hl)
  have := hne _ hi
  have := hne _ hj
  omega

include M in
theorem gap_contact (hnt : ¬P.touching C) (hi : i ∈ P.L) (hj : j ∈ P.L) (hl : l ∈ P.L)
    (h0 : C.num (P.v i) = 0) (h1 : 0 < C.num (P.v j)) (h2 : C.num (P.v j) < C.num (P.v l)) :
    4 ≤ C.num (P.v j) ∧ ∃ k ∈ P.T,
      C.num (F.next (P.v i) k) = 1 ∧
      C.num (F.next (P.v j) k) = C.num (P.v j) - 1 ∧
      2 ≤ C.num (F.next (P.v l) k) ∧
      C.num (F.next (P.v l) k) + 1 < C.num (P.v j) := by
  have hij : i ≠ j := fun e => by rw [← e,h0] at h1; omega
  have hil : i ≠ l := fun e => by rw [← e,h0] at h2; omega
  have hjl : j ≠ l := fun e => by rw [e] at h2; omega
  have hs : P.L.card = 3 := P.split_size M F C hnt
  have hT : P.T.card = 3 := by rw [T,card_sdiff_of_subset P.subset,P.big,F.full.dim,hs]
  have hsize : C.num (P.v l) < 41 := by
    by_contra! h
    apply hnt
    refine ⟨l,hl,i,hi,Fin.ext ?_⟩
    rw [Fin.val_add]
    change C.num (P.v i) = (C.num (P.v l) + 1) % 42
    have := C.bound (P.v l)
    omega
  have hprev : 1 < C.num (P.v j) := by
    by_contra! h
    apply hnt
    refine ⟨i,hi,j,hj,Fin.ext ?_⟩
    rw [Fin.val_add]
    change C.num (P.v j) = (C.num (P.v i) + 1) % 42
    omega
  obtain ⟨a,ha,_,_,_,he,_⟩ := P.side_neighbors F C hnt hi
  have hia : C.num (F.next (P.v i) a) = 1 := by
    unfold Wheel.num
    rw [he,Fin.val_add]
    change (C.num (P.v i) + 1) % 42 = 1
    rw [h0]
  have first := P.narrow_gap M F C hnt hi hj hl h0 h1 h2 ha (by omega) hl
  obtain ⟨_,_,d,hd,_,_,ed⟩ := P.side_neighbors F C hnt hj
  have hjd : C.num (F.next (P.v j) d) = C.num (P.v j) - 1 := by
    have h := congrArg Fin.val ed
    rw [Fin.val_add] at h
    change C.num (P.v j) = (C.num (F.next (P.v j) d) + 1) % 42 at h
    have := C.bound (F.next (P.v j) d)
    omega
  have hgap (r : I) (hr : r ∈ P.L) : ¬(C.index (P.v i) < C.index (P.v r) ∧
      C.index (P.v r) < C.index (P.v j)) := by
    have heq : ({i,j,l} : Finset I) = P.L := eq_of_subset_of_card_le
      (insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hl))) (by
        rw [hs,show ({i,j,l} : Finset I).card = 3 from card_eq_three.mpr ⟨i,j,l,hij,hil,hjl,rfl⟩])
    rw [← heq,mem_insert,mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl|rfl <;> unfold Wheel.num at * <;> omega
  have hmid : C.num (F.next (P.v i) d) < C.num (P.v j) := by
    have hsub : P.T.erase d ⊆ active (F.next (P.v j) d).val :=
      fun _ h => F.keeps (P.trans_active hj hd) (P.trans_active hj (mem_erase.mp h).2)
        (mem_erase.mp h).1
    exact (P.in_gap F C hi hj hd (by unfold Wheel.num at *; omega) hgap hsub
      (by unfold Wheel.num at *; omega) (by unfold Wheel.num at *; omega)).2.1
  have second := P.narrow_gap M F C hnt hi hj hl h0 h1 h2 hd hmid hl
  obtain ⟨p,hp,q,hq,hnpq,hps,hqs⟩ := P.side_neighbors F C hnt hl
  have outside (r : I) (hr : C.num (F.next (P.v l) r) < C.num (P.v j)) :
      r ≠ p ∧ r ≠ q := by
    have ep := congrArg Fin.val hps
    have eq := congrArg Fin.val hqs
    rw [Fin.val_add] at ep eq
    change C.num (F.next (P.v l) p) = (C.num (P.v l)+1) % 42 at ep
    change C.num (P.v l) = (C.num (F.next (P.v l) q)+1) % 42 at eq
    constructor <;> intro e <;> rw [e] at hr <;> omega
  obtain ⟨hap,haq⟩ := outside a first.2
  obtain ⟨hdp,hdq⟩ := outside d second.2
  have hcover : ({a,p,q} : Finset I) = P.T := eq_of_subset_of_card_le
    (insert_subset ha (insert_subset hp (singleton_subset_iff.mpr hq))) (by
      rw [hT,show ({a,p,q} : Finset I).card = 3 from card_eq_three.mpr ⟨a,p,q,hap,haq,hnpq,rfl⟩])
  rw [← hcover,mem_insert,mem_insert,mem_singleton] at hd
  have hda := hd.resolve_right (not_or.mpr ⟨hdp,hdq⟩)
  subst d
  have := C.num_inj.ne (P.next_injective F hi hl ha hil)
  have := C.num_inj.ne (P.next_injective F hj hl ha hjl)
  exact ⟨by omega,a,ha,hia,hjd,by omega,by omega⟩

include M F in
theorem across (hnt : ¬P.touching C) (hi : i ∈ P.L) (hj : j ∈ P.L) (hl : l ∈ P.L)
    {a b' : ℕ} (h0 : C.num (P.v i) = 0) (h1 : C.num (P.v j) = a)
    (h2 : C.num (P.v l) = a+b') (hp : 0 < a) (hq : 0 < b') :
    4 ≤ a ∧ FortyTwo.across a b' = true := by
  obtain ⟨ha,k,hk,he,hf,hg,hh⟩ := P.gap_contact M F C hnt hi hj hl h0 (by omega) (by omega)
  have ht := P.residue M F C hi hj hl hk
  rw [h0,h1,h2,he,hf,h1] at ht
  refine ⟨by omega,?_⟩
  unfold FortyTwo.across
  apply List.any_eq_true.mpr
  refine ⟨C.num (F.next (P.v l) k),List.mem_range.mpr (by omega),?_⟩
  rw [Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨hg,by omega⟩,ht⟩

include M F in
theorem turns (hnt : ¬ P.touching C) (hi : i ∈ P.L) (hj : j ∈ P.L) (hl : l ∈ P.L)
    {a b' : ℕ} (h0 : C.num (P.v i) = 0) (h1 : C.num (P.v j) = a)
    (h2 : C.num (P.v l) = a+b') (hp : 0 < a) (hq : 0 < b') :
    4 ≤ a ∧ 4 ≤ b' ∧ a + b' + 4 ≤ 42 ∧ FortyTwo.split a b' = true := by
  obtain ⟨ha,hA⟩ := P.across M F C hnt hi hj hl h0 h1 h2 hp hq
  have hq' := C.bound (P.v l)
  have hb := P.across M F (C.shift (C.index (P.v j)))
    (fun h => hnt ((P.touching_shift _ _).mp h)) hj hl hi
    (a := b') (b' := 42-a-b')
    (by rw [C.num_shift]; unfold Wheel.num at *; omega)
    (by rw [C.num_shift]; unfold Wheel.num at *; omega)
    (by rw [C.num_shift]; unfold Wheel.num at *; omega) hq (by omega)
  have hc := P.across M F (C.shift (C.index (P.v l)))
    (fun h => hnt ((P.touching_shift _ _).mp h)) hl hi hj
    (a := 42-a-b') (b' := a)
    (by rw [C.num_shift]; unfold Wheel.num at *; omega)
    (by rw [C.num_shift]; unfold Wheel.num at *; omega)
    (by rw [C.num_shift]; unfold Wheel.num at *; omega) (by omega) hp
  refine ⟨ha,hb.1,by omega,?_⟩
  simp [FortyTwo.split,hA,hb.2,hc.2]

include M F in
theorem spacings (hnt : ¬P.touching C) (hi : i ∈ P.L) (hj : j ∈ P.L) (hl : l ∈ P.L)
    (h0 : C.num (P.v i) = 0) (h1 : 0 < C.num (P.v j)) (h2 : C.num (P.v j) < C.num (P.v l)) :
    (C.num (P.v j) = 14 ∧ C.num (P.v l) = 28) ∨
      (C.num (P.v j) = 12 ∧ C.num (P.v l) = 27) ∨
      (C.num (P.v j) = 15 ∧ C.num (P.v l) = 27) ∨
      (C.num (P.v j) = 15 ∧ C.num (P.v l) = 30) := by
  obtain ⟨ha,hb,hc,ht⟩ := P.turns M F C hnt hi hj hl h0 rfl
    (b' := C.num (P.v l) - C.num (P.v j)) (by omega) h1 (by omega)
  have := FortyTwo.gaps ha hb hc ht
  omega

end Packet

end RankCompetition.NR01.Odd.Slice

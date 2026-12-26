module

public import RankCompetition.NR01.ShadowForkShape

/-!
# Arm restrictions at a nonconsecutive triangle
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

theorem not_touching (_h : F.Fork x i j) (h0 : C.num x = 0)
    (hfar : Far (C.num (F.next x i)) (C.num (F.next x j)))
    {P : Packet W b} (hL : P.L = {F.add x i,i,j})
    (ha : P.v (F.add x i) = x) (hi : P.v i = F.next x i) (hj : P.v j = F.next x j) :
    ¬P.touching C := by
  have all (r : I) (hr : r ∈ P.L) :
      C.num (P.v r) = 0 ∨ C.num (P.v r) = C.num (F.next x i) ∨
        C.num (P.v r) = C.num (F.next x j) := by
    rw [hL,mem_insert,mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl|rfl
    · exact Or.inl (by rw [ha,h0])
    · exact Or.inr (Or.inl (congrArg C.num hi))
    exact Or.inr (Or.inr (congrArg C.num hj))
  rintro ⟨r,hr,s,hs,he⟩
  have e := congrArg Fin.val he
  rw [Fin.val_add] at e
  change C.num (P.v s) = (C.num (P.v r) + 1) % 42 at e
  have := all _ hr
  have := all _ hs
  unfold Far at hfar
  omega

include M in
theorem small_exit_unique (h : F.Fork x i j) (h0 : C.num x = 0)
    (hfar : Far (C.num (F.next x i)) (C.num (F.next x j)))
    (hk : k ∈ active x.val) (hl : l ∈ active x.val)
    (h1 : C.num (F.next x k) = 1) (h2 : C.num (F.next x l) = 2) : False := by
  obtain ⟨P,hL,hU,ha,hi,hj⟩ := F.rooted M C h
  have ht := F.not_touching C h h0 hfar hL ha hi hj
  have hA : F.add x i ∈ P.L := by rw [hL]; simp
  have hI : i ∈ P.L := by rw [hL]; simp
  have hJ : j ∈ P.L := by rw [hL]; simp
  have hT : P.T.card = 3 := by
    rw [Packet.T,card_sdiff_of_subset P.subset,P.big,F.full.dim,P.triangles M F C]
  unfold Far at hfar
  have e0 : C.num (P.v (F.add x i)) = 0 := by rw [ha,h0]
  have hi' : 0 < C.num (P.v i) := by rw [hi]; omega
  have hj' : C.num (P.v i) < C.num (P.v j) := by rw [hi,hj]; omega
  obtain ⟨p,hp,q,hq,hpq,hps,hqs⟩ := P.side_neighbors F C ht hJ
  have ep := congrArg Fin.val hps
  have eq := congrArg Fin.val hqs
  rw [Fin.val_add] at ep eq
  change C.num (F.next (P.v j) p) = (C.num (P.v j)+1) % 42 at ep
  change C.num (P.v j) = (C.num (F.next (P.v j) q)+1) % 42 at eq
  have separated (r : I) (hr : r ∈ active x.val) (hr1 : C.num (F.next x r) ≤ 2) :
      r ∈ P.T ∧ r ≠ p ∧ r ≠ q := by
    have hrT : r ∈ P.T := by
      rw [Packet.T,hU,hL]
      refine mem_sdiff.mpr ⟨mem_insert_of_mem hr,?_⟩
      simp only [mem_insert,mem_singleton]
      rintro (e|e|e)
      · exact F.enters h.left (e ▸ hr)
      · rw [e] at hr1
        omega
      rw [e] at hr1
      omega
    have hlt := (P.narrow_gap M F C ht hA hI hJ e0 hi' hj' hrT
      (by rw [ha,hi]; omega) hJ).2
    have hi'' : C.num (P.v i) = C.num (F.next x i) := congrArg C.num hi
    have hj'' : C.num (P.v j) = C.num (F.next x j) := congrArg C.num hj
    refine ⟨hrT,?_,?_⟩ <;> intro e <;> rw [e] at hlt <;> omega
  obtain ⟨hkT,hkp,hkq⟩ := separated k hk (by omega)
  obtain ⟨hlT,hlp,hlq⟩ := separated l hl h2.le
  have hc : ({k,p,q} : Finset I) = P.T := eq_of_subset_of_card_le
    (insert_subset hkT (insert_subset hp (singleton_subset_iff.mpr hq))) (by
      rw [hT,show ({k,p,q} : Finset I).card = 3 from card_eq_three.mpr ⟨k,p,q,hkp,hkq,hpq,rfl⟩])
  rw [← hc,mem_insert,mem_insert,mem_singleton] at hlT
  rw [hlT.resolve_right (not_or.mpr ⟨hlp,hlq⟩)] at h2
  omega

include M in
theorem centered_far (h : F.Fork x i j) (d : F.Fork x k l) (h0 : C.num x = 0)
    (hfar : Far (C.num (F.next x i)) (C.num (F.next x j)))
    (hb : C.num (F.next x j) ≤ 28)
    (h1 : C.num (F.next x k) = 1) (h2 : C.num (F.next x l) = 41)
    (hne : F.add x i ≠ F.add x k) : False := by
  obtain ⟨P,hL,_,ha,hi,hj⟩ := F.rooted M C h
  have ht := F.not_touching C h h0 hfar hL ha hi hj
  have hA : F.add x i ∈ P.L := by rw [hL]; simp
  have hI : i ∈ P.L := by rw [hL]; simp
  have hJ : j ∈ P.L := by rw [hL]; simp
  unfold Far at hfar
  have e0 : C.num (P.v (F.add x i)) = 0 := by rw [ha,h0]
  have hi' : 0 < C.num (P.v i) := by rw [hi]; omega
  have hj' : C.num (P.v i) < C.num (P.v j) := by rw [hi,hj]; omega
  obtain ⟨_,r,hr,he,hf,hg,hh⟩ := P.gap_contact M F C ht hA hI hJ e0 hi' hj'
  obtain ⟨h3,h4,h5,h6⟩ := P.turns M F C ht hA hI hJ e0 rfl
    (b' := C.num (P.v j) - C.num (P.v i)) (by omega) hi' (by omega)
  have heq := P.residue M F C hA hI hJ hr
  rw [e0,he,hf] at heq
  have hsum : C.num (P.v i) + (C.num (P.v j) - C.num (P.v i)) = C.num (P.v j) := by omega
  have hh' := FortyTwo.small_center h3 h4 (by omega) (by rw [hsum,hj]; exact hb)
    h6 hg hh (by rw [hsum]; exact heq)
  rw [hsum,hj] at hh'
  have hrv : r ∈ active x.val := by rw [← ha]; exact P.trans_active hA hr
  rw [ha] at he
  have hrk := F.next_inj x hrv d.left (C.num_inj (he.trans h1.symm))
  rw [hrk] at hh'
  have hd : F.add x k ≠ F.add x j := by rw [← h.common]; exact hne.symm
  have hle := F.corner_order C d.left h.right hd h0 h1 (by omega)
  exact F.center_obstruction M C d h.right h0 h1 h2 hh'.1 (hle.trans hh'.2)

theorem far_back (h : Far (C.num (F.next x i)) (C.num (F.next x j))) :
    Far (C.back.num (F.next x j)) (C.back.num (F.next x i)) := by
  rw [Wheel.num_back,Wheel.num_back]
  unfold Far at *
  omega

include M in
theorem close_far (h : F.Fork x i j) (d : F.Fork x k l) (h0 : C.num x = 0)
    (hfar : Far (C.num (F.next x i)) (C.num (F.next x j)))
    (hclose : Close (C.num (F.next x k)) (C.num (F.next x l)))
    (hne : F.add x i ≠ F.add x k) : False := by
  have h0' : C.back.num x = 0 := by rw [Wheel.num_back,h0]
  have hfar' := F.far_back C hfar
  rcases hclose with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact F.small_exit_unique M C h h0 hfar d.left d.right h1 h2
  · by_cases he : C.num (F.next x j) ≤ 28
    · exact F.centered_far M C h d h0 hfar he h1 h2 hne
    apply F.centered_far M C.back h.swap d.swap h0' hfar'
    · rw [Wheel.num_back]
      unfold Far at hfar
      omega
    · rw [Wheel.num_back,h2]
    · rw [Wheel.num_back,h1]
    rw [← h.common,← d.common]
    exact hne
  exact F.small_exit_unique M C.back h.swap h0' hfar' d.right d.left
    (by rw [Wheel.num_back,h2]) (by rw [Wheel.num_back,h1])

end FiveSlice

end RankCompetition.NR01.Odd.Slice

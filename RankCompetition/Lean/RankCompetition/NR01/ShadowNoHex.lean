module

public import RankCompetition.NR01.ShadowHexCross
public import RankCompetition.NR01.ShadowSpacing

/-!
# No hexagonal face at order 42
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Slice

variable {I : Type*} [Fintype I] {W : Submodule ℝ (I → ℝ)} {b : I → ℝ}

namespace Belt

variable {S : Finset I} (F : FiveSlice W b) (D : Belt W b S 6) {u k : I}

variable {l n : I} {m : ℕ} (M : Picture m W b) (C : Wheel W b)

include M C in
theorem ear_block (h : D.Aligned F k l n u) :
    ∃ P : Packet W b, P.Filled ∧ D.d 0 ∈ P.T ∧ P.T.erase (D.d 0) ⊆ S ∧
      P.Member (D.pt 5) ∧ P.Member (D.pt 0) := by
  have hi := F.isolated M C
  have hl : l ∈ S := h.second.member
  have hn : n ∈ S := h.third.member
  have he : 5 ∈ D.starts F l := D.shift_ear F hi h.second
  have ht : F.add (D.pt 5) l = D.d 1 := (D.ear_iff F hl 5).mp ((D.mem_starts F).mp he)
  have hf : F.Fork (D.pt 5) l (D.d 5) :=
    ⟨D.mem _ hl,D.first _,fun e => D.off _ (e ▸ hl),ht.trans (D.side_label F 5).symm⟩
  obtain ⟨P,hL,hU,h1,_,h5⟩ := F.rooted M C hf
  rw [ht] at hL hU h1
  have hw : n ∈ active (D.out F k 2).val :=
    D.out_preserves F h.main.member 2 (mem_erase.mpr ⟨h.kn.symm,hn⟩)
  have h5w : D.d 5 ∈ active (D.out F k 2).val :=
    h.main.two ▸ D.entered F h.main.member 2
  have hLw : l ∈ active (D.out F k 2).val :=
    D.out_preserves F h.main.member 2 (mem_erase.mpr ⟨h.kl.symm,hl⟩)
  refine ⟨P,⟨F.next (D.out F k 2) n,?_⟩,?_,?_,⟨_,?_,h1⟩,⟨_,?_,h5.trans (D.advance F 5)⟩⟩
  · rw [hL,← D.cross_tip F hi h]
    exact insert_subset ((F.star _).adds _ hw) (insert_subset (F.keeps hw hLw h.ln)
      (singleton_subset_iff.mpr (F.keeps hw h5w (fun e => D.off _ (e.symm ▸ hn)))))
  · rw [Packet.T,hU,hL]
    exact mem_sdiff.mpr ⟨mem_insert_of_mem (D.second 5),by
      simp [D.injective.eq_iff,show D.d 0 ≠ l from fun e => D.off _ (e.symm ▸ hl)]⟩
  · intro j hj
    rw [Packet.T,hU,hL,D.act] at hj
    simp only [mem_erase,mem_sdiff,mem_insert,mem_singleton] at hj
    have hz : (5:Fin 6)+1 = 0 := rfl
    rw [hz] at hj
    tauto
  · rw [hL]; simp
  rw [hL]; simp

include M C in
theorem no_aligned (h : D.Aligned F k l n u) : False := by
  obtain ⟨P,hp,h0,hs,h5,hz⟩ := D.ear_block F M C h
  obtain ⟨Q,hq,_,_,h1,h2⟩ := (D.rotate 2).ear_block F M C (D.shift_aligned F (F.isolated M C) h)
  have outside (r : Fin 6) (hr : 0 ≠ r) (hr' : 0 ≠ r+1) : ¬ P.Member (D.pt r) :=
    fun e => D.not_adjacent r _ hr hr' ((P.member_iff F).mp e h0)
  have hl : Linked (D.pt 1) (D.pt 2) := by
    have he := F.linked (D.first 1)
    rw [D.advance F] at he
    exact he
  exact P.excludes_edge M F C hp h0 hq D.size hs (D.mem 5) (D.mem 0) h5 hz
    (D.pt_injective.ne (by decide)) (D.mem 1) (D.mem 2) (D.mem 3) (D.mem 4)
    (outside 1 (by decide) (by decide)) (outside 2 (by decide) (by decide))
    (outside 3 (by decide) (by decide)) (outside 4 (by decide) (by decide)) h1 h2 hl
    (D.pt_injective.ne (by decide)) (D.pt_injective.ne (by decide))
    (D.pt_injective.ne (by decide)) (D.pt_injective.ne (by decide))
    (D.pt_injective.ne (by decide))

include M C D F in
theorem no_six : False := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by rw [D.size]; decide)
  obtain ⟨E,u,h⟩ := D.normalized F (F.isolated M C) hi
  obtain ⟨l,n,ha⟩ := E.aligned F (F.isolated M C) h
  exact E.no_aligned F M C ha

end Belt

namespace FiveSlice

variable {S : Finset I} {m : ℕ} (F : FiveSlice W b) (M : Picture m W b) (C : Wheel W b)

include M C F in
theorem polygon_five (hs : S.card = 3) :
    (onFace W b S).card ≤ 5 := by
  by_contra! hl
  obtain ⟨x,hx⟩ := card_pos.mp (lt_trans (by decide : 0 < 5) hl)
  obtain ⟨a,d,ha,hd,ne,e⟩ := F.lower_data (mem_onFace.mp hx) hs
  obtain ⟨t,ht,D,_⟩ := F.belt hs e ha hd ne
  have he := F.polygon_bound (F.isolated M C) hs
  rw [D.count F] at he hl
  have eq : t = 6 := by omega
  subst t
  exact D.no_six F M C

end FiveSlice
end RankCompetition.NR01.Odd.Slice

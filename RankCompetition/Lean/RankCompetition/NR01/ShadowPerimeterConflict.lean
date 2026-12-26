module

public import RankCompetition.NR01.ShadowPerimeterMirror

/-!
# A center forces another center beside a regular pair
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Cubic

open Gon

variable {n : ℕ}

open Slice

namespace Perimeter

variable {r d : ℕ} [NeZero n] (F : Perimeter n r d) {i j a b x y : Fin n} {s t : Fin r}

variable {U : Finset (Fin r)}

theorem conflict (hn : 35 ≤ n) (hs : 2*(d+1) < n) (ht : 2*(r+1-d+1) < n)
    (hx : F.ready i) (hx' : F.ready (i+1)) (hy : F.dual.ready i) (hy' : F.dual.ready (i+1))
    (hb : F.mirror.Band (-(i+1)-1)) (ha : F.dual.Band (i-1))
    (hP : F.Turn i) (hnP : ¬ F.Turn (i+1)) : False := by
  have hnD : ¬ F.dual.Turn i := F.isolated_turn hn hP
  have hre : F.dual.dual.ready (i-1) := F.double_ready (by rw [sub_add_cancel];exact hx)
  have hD' : F.dual.Turn (i+1) := by
    by_contra h'
    obtain ⟨V,hv⟩ := F.dual.clean_exists hy hy' (F.double_ready hx').1
    exact hnP (F.double_turn.mp (F.dual.switch hv ha hre hnD h'))
  obtain ⟨U,hu⟩ := hP
  obtain ⟨V,hv⟩ := hD'
  obtain ⟨p,hup,hp,_,_⟩ := F.mark hu
  have hpu : p ∈ U := by rw [hup];simp
  have hg := F.rear_gain hn hs hx hx' hy' hb hnP hu hp hpu
  have hsub := (F.B_left (i+1)).trans (F.from_block hu.2.2.2)
  rw [hup] at hsub
  have hpb : p ∈ F.B (i+1) := by
    by_contra h'
    have he : F.B (i+1) ⊆ F.A i :=
      fun _ h => (mem_insert.mp (hsub h)).resolve_left (fun e => h' (e ▸ h))
    exact (F.contact.mp he).elim (cyclic_step F.size i).1 (cyclic_step F.size i).2
  have hnv : p ∉ F.dual.A (i+1) := by rw [F.duoff,mem_compl,not_not];exact hpb
  have hpv : p ∈ V := by
    have h0 := hv.2.1
    rw [add_sub_cancel_right] at h0
    apply F.dual.from_block h0
    rw [F.duoff,mem_compl]
    exact fun e => hp (F.B_left _ e)

  exact F.gain_conflict hg (F.dual.front_gain hn ht hy hy' ha hre hnD hv hnv hpv) hsub

theorem has_turn (hw : F.PairWide) (hall : ∀ j, F.regular j)
    (h : F.Clean U i) (hb : F.Band (i-1)) : F.Turn i ∨ F.Turn (i+1) := by
  by_contra! hn
  have hs := F.just_two h hn.1 hn.2
  obtain ⟨h1,h2⟩ := dist_step F.size (i-1)
  rw [sub_add_cancel] at h1 h2
  have hlim (x : Fin n) (hx : x ∈ F.block U) : x = i ∨ x = i+1 := by
    have hp := Joint.past_start (show x ≠ i-1 from fun e => hs.before (e ▸ hx))
    have hu := F.limit h hs hb ((F.B_left _).trans (F.from_block hx))
    rcases show (x-(i-1)).val = 1 ∨ (x-(i-1)).val = 2 by omega with he|he
    · exact Or.inl (sub_left_inj.mp (Fin.ext (he.trans h1.symm)))
    exact Or.inr (sub_left_inj.mp (Fin.ext (he.trans h2.symm)))
  obtain ⟨p,_,_,hp⟩ := F.missing h.size h.first
  obtain ⟨q,_,_,hq⟩ := F.missing h.size h.second
  have hsub : (univ.filter fun s => 0 < F.massRow i s) ⊆ ({p,q} : Finset _) := by
    intro k hk
    have hpos := (mem_filter.mp hk).2
    by_contra hn'
    have hmem : k ∈ U := Classical.byContradiction fun h' =>
      hpos.ne' (F.trace_supported h.first h.second h')
    rw [mem_insert,mem_singleton,not_or] at hn'
    apply hpos.not_ge
    apply F.trace_fixed h.first h.second h.left h.right h.row
    refine ⟨h.size,hmem,?_⟩
    intro j hj
    have he : U.erase k = F.A j := eq_of_subset_of_card_le hj (by
      have := h.size
      have := card_erase_add_one hmem
      rw [show (F.A j).card = d from hall j]
      omega)
    have hx : j ∈ F.block U := F.mem_block.mpr ⟨hall _,by rw [← he];exact erase_subset _ _⟩
    rcases hlim j hx with rfl|rfl
    · exact notMem_erase _ _ (he.symm ▸ (show k ∈ F.A j by
        rw [hp];exact mem_erase.mpr ⟨hn'.1,hmem⟩))
    exact notMem_erase _ _ (he.symm ▸ (show k ∈ F.A (i+1) by
      rw [hq];exact mem_erase.mpr ⟨hn'.2,hmem⟩))
  have hle := (hw i).trans (card_le_card hsub)
  have := card_insert_le p ({q} : Finset _)
  rw [card_singleton] at this
  omega

end Perimeter

end RankCompetition.NR01.Odd.Cubic

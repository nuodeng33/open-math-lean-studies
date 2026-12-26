module

public import RankCompetition.NR01.ShadowPatch

/-!
# Detecting a turn from one star of regular neighbors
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

def Strong (i : Fin n) : Prop := ∀ k ∈ F.A i, ∀ j, (F.A i).erase k ⊆ F.A j → F.regular j

theorem patch_turn (hw : F.PairWide) (hs : F.Strong i)
    (h : F.Clean U i) (hb : F.Band (i-1)) : F.Turn i ∨ F.Turn (i+1) := by
  by_contra! hn
  have hs2 := F.just_two h hn.1 hn.2
  obtain ⟨h1,h2⟩ := dist_step F.size (i-1)
  rw [sub_add_cancel] at h1 h2
  have hlim (x : Fin n) (hx : x ∈ F.block U) : x = i ∨ x = i+1 := by
    have hp := Joint.past_start (show x ≠ i-1 from fun e => hs2.before (e ▸ hx))
    have hu := F.limit h hs2 hb ((F.B_left _).trans (F.from_block hx))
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
    have hr : F.regular j := hs k (by rw [hp];exact mem_erase.mpr ⟨hn'.1,hmem⟩) j
      (fun _ hr => hj (mem_erase.mpr ⟨(mem_erase.mp hr).1,F.from_block h.first (mem_erase.mp hr).2⟩))
    have he : U.erase k = F.A j := eq_of_subset_of_card_le hj (by
      have := h.size
      have := card_erase_add_one hmem
      rw [show (F.A j).card = d from hr]
      omega)
    have hx : j ∈ F.block U := F.mem_block.mpr ⟨hr,by rw [← he];exact erase_subset _ _⟩
    rcases hlim j hx with rfl|rfl
    · exact notMem_erase _ _ (he.symm ▸ (show k ∈ F.A j by
        rw [hp];exact mem_erase.mpr ⟨hn'.1,hmem⟩))
    exact notMem_erase _ _ (he.symm ▸ (show k ∈ F.A (i+1) by
      rw [hq];exact mem_erase.mpr ⟨hn'.2,hmem⟩))
  have hle := (hw i).trans (card_le_card hsub)
  have := card_insert_le p ({q} : Finset _)
  rw [card_singleton] at this
  omega

theorem patch_adjacent (hn : 35 ≤ n) (hd : d ≤ 7) (hk : r+1-d ≤ 7) (h : F.Patch i)
    (hc : F.Turn i) : F.Turn (i+1) := by
  by_contra he
  obtain ⟨_,_,hy,hy',_⟩ := F.patch_rows h
  exact F.conflict hn (by omega) (by omega) h.left h.right hy hy'
    (F.mirror.patch_bands (F.mirror_patch h) hd hk).1 (F.patch_bands h hd hk).2.2 hc he

theorem patch_grow (hn : 35 ≤ n) (hd : d ≤ 7) (hk : r+1-d ≤ 7) (h : F.Patch i)
    (hU : F.Clean U i) (h₁ : F.Turn i) (h₂ : F.Turn (i+1)) :
    i-1-1 ∈ F.block U ∧ i-1 ∈ F.block U := by
  obtain ⟨V,hv⟩ := h₁
  obtain ⟨W,hw⟩ := h₂
  have hprev := hw.2.1
  rw [add_sub_cancel_right] at hprev
  have heV := F.pairs_equal hU.size hv.1 hU.first hv.2.2.1 hU.second hv.2.2.2
    (cyclic_step F.size i).1.symm
  have heW := F.pairs_equal hU.size hw.1 hU.first hprev hU.second hw.2.2.1
    (cyclic_step F.size i).1.symm
  subst V W
  exact ⟨F.extend hn (by omega) hU (F.patch_bands h hd hk).2.1 (F.patch_rows h).1 hv.2.1 hw.2.2.2,
    hv.2.1⟩

theorem patch_large (hn : 35 ≤ n) (hd : d ≤ 7) (hk : r+1-d ≤ 7) (h : F.Patch i)
    (hw : F.PairWide) (hs : F.Strong i) :
    ∃ U, U.card = d+1 ∧ 6 ≤ (F.block U).card := by
  obtain ⟨U,hU⟩ := F.clean_exists h.left h.right (F.patch_rows h).2.2.1.1
  let j := -(i+1)
  have h1 : -j = i+1 := neg_neg _
  have h2 : -(j+1) = i := by unfold j; abel
  have hg : F.mirror.Patch j := F.mirror_patch h
  have e₁ : F.mirror.Turn j ↔ F.Turn (i+1) := by rw [F.mirror_turn,h1]
  have e₂ : F.mirror.Turn (j+1) ↔ F.Turn i := by rw [F.mirror_turn,h2]
  have both : F.Turn i ∧ F.Turn (i+1) := by
    rcases F.patch_turn hw hs hU (F.patch_bands h hd hk).1 with hp|hp
    · exact ⟨hp,F.patch_adjacent hn hd hk h hp⟩
    exact ⟨e₂.mp (F.mirror.patch_adjacent hn hd hk hg (e₁.mpr hp)),hp⟩
  have hV : F.mirror.Clean U j := by
    refine ⟨hU.size,?_,?_,(F.mirror.patch_rows hg).2.2.1.1,hg.left,hg.right⟩
    · rw [F.mirror_block,h1]
      exact hU.second
    rw [F.mirror_block,h2]
    exact hU.first
  obtain ⟨h0,hp⟩ := F.patch_grow hn hd hk h hU both.1 both.2
  obtain ⟨h5,h4⟩ := F.mirror.patch_grow hn hd hk hg hV (e₁.mpr both.2) (e₂.mpr both.1)
  rw [F.mirror_block,show -(j-1-1) = i+1+1+1 by unfold j;abel] at h5
  rw [F.mirror_block,show -(j-1) = i+1+1 by unfold j;abel] at h4
  exact ⟨U,hU.size,six hn h0 hp hU.first hU.second h4 h5⟩

end Perimeter

end RankCompetition.NR01.Odd.Cubic

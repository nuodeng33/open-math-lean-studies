module

public import RankCompetition.NR01.ShadowPerimeterClear

/-!
# A block of six regular vertices at any clean pair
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

theorem adjacent (hn : 35 ≤ n) (hd : d ≤ 7) (hk : r+1-d ≤ 7) (h : F.Clear i)
    (hc : F.Turn i) : F.Turn (i+1) := by
  by_contra he
  obtain ⟨_,_,hy,hy',_⟩ := F.close_rows h
  exact F.conflict hn (by omega) (by omega) h.left h.right hy hy'
    (F.mirror.bands (F.mirror_clear h) hd hk).1 (F.bands h hd hk).2.2 hc he

theorem grow (hn : 35 ≤ n) (hd : d ≤ 7) (hk : r+1-d ≤ 7) (h : F.Clear i)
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
  exact ⟨F.extend hn (by omega) hU (F.bands h hd hk).2.1 (F.close_rows h).1 hv.2.1 hw.2.2.2,
    hv.2.1⟩

theorem large (hn : 35 ≤ n) (hd : d ≤ 7) (hk : r+1-d ≤ 7) (h : F.Clear i)
    (hw : F.PairWide) :
    ∃ U, U.card = d+1 ∧ 6 ≤ (F.block U).card := by
  obtain ⟨U,hU⟩ := F.clean_exists h.left h.right (F.close_rows h).2.2.1.1
  let j := -(i+1)
  have h1 : -j = i+1 := neg_neg _
  have h2 : -(j+1) = i := by unfold j; abel
  have hg : F.mirror.Clear j := F.mirror_clear h
  have e₁ : F.mirror.Turn j ↔ F.Turn (i+1) := by rw [F.mirror_turn,h1]
  have e₂ : F.mirror.Turn (j+1) ↔ F.Turn i := by rw [F.mirror_turn,h2]
  have both : F.Turn i ∧ F.Turn (i+1) := by
    rcases F.has_turn hw h.all hU (F.bands h hd hk).1 with hp|hp
    · exact ⟨hp,F.adjacent hn hd hk h hp⟩
    exact ⟨e₂.mp (F.mirror.adjacent hn hd hk hg (e₁.mpr hp)),hp⟩
  have hV : F.mirror.Clean U j := by
    refine ⟨hU.size,?_,?_,(F.mirror.close_rows hg).2.2.1.1,hg.left,hg.right⟩
    · rw [F.mirror_block,h1]
      exact hU.second
    rw [F.mirror_block,h2]
    exact hU.first
  obtain ⟨h0,hp⟩ := F.grow hn hd hk h hU both.1 both.2
  obtain ⟨h5,h4⟩ := F.mirror.grow hn hd hk hg hV (e₁.mpr both.2) (e₂.mpr both.1)
  rw [F.mirror_block,show -(j-1-1) = i+1+1+1 by unfold j;abel] at h5
  rw [F.mirror_block,show -(j-1) = i+1+1 by unfold j;abel] at h4
  exact ⟨U,hU.size,six hn h0 hp hU.first hU.second h4 h5⟩

end Perimeter

end RankCompetition.NR01.Odd.Cubic

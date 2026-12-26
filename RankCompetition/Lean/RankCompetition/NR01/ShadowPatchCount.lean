module

public import RankCompetition.NR01.ShadowPatchTurn

/-!
# A bound for exceptional stars on both lifts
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

open Fin.CommRing

theorem patch_count (hn : 35 ≤ n) (hd : d ≤ 7) (hk : r+1-d ≤ 7)
    (hw : F.PairWide)
    (hcap : ∀ U : Finset (Fin r), U.card = d+1 → (F.block U).card ≤ 5)
    {E X Y Z D : Finset (Fin n)}
    (he : ∀ i ∉ E, i ∉ Z → F.ready i ∧ F.Strong i)
    (hx : ∀ i ∉ X, i ∉ Z → F.ready i)
    (hy : ∀ i ∉ Y, i ∉ D → F.dual.ready i)
    (hz : ∀ i ∉ Z, F.regular i) (hd' : ∀ i ∉ D, F.dual.regular i) :
    n ≤ E.card + X.card + 5*Y.card + 19*Z.card + 17*D.card := by
  have hsub : (univ : Finset (Fin n)) ⊆
      E ∪ X.image (· - 1) ∪ blocked Y 2 ∪ blocked Z 9 ∪ blocked D 8 := by
    intro i _
    by_contra hall
    simp only [mem_union,not_or] at hall
    obtain ⟨⟨⟨⟨hl,hr⟩,hy'⟩,hz'⟩,hD⟩ := hall
    have hi : i+1 ∉ X := fun h => hr (mem_image.mpr ⟨_,h,add_sub_cancel_right _ _⟩)
    have hz₀ : i ∉ Z := by simpa using (outside hz' 0 (by decide)).1
    have hz₁ : i+1 ∉ Z := by simpa using (outside hz' 1 (by decide)).1
    obtain ⟨hx₀,hs⟩ := he _ hl hz₀
    have hc : F.Patch i := by
      refine ⟨hx₀,hx _ hi hz₁,?_,?_,?_⟩
      · intro k h
        obtain ⟨h₁,h₂⟩ := outside hy' k h
        obtain ⟨h₃,h₄⟩ := outside hD k (by omega)
        exact ⟨hy _ h₁ h₃,hy _ h₂ h₄⟩
      · intro k h
        obtain ⟨h₁,h₂⟩ := outside hD k h
        exact ⟨hd' _ h₁,hd' _ h₂⟩
      intro k h
      refine ⟨hz _ (outside hz' k h).1,hz _ ?_⟩
      cases k with
      | zero => simpa using hz₁
      | succ l =>
        rw [Nat.cast_succ,show i+1-((l:Fin n)+1)=i-l by abel]
        exact (outside hz' l (by omega)).2
    obtain ⟨U,hu,hle⟩ := F.patch_large hn hd hk hc hw hs
    exact (show 5 < (F.block U).card from hle).not_ge (hcap U hu)
  have h := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_univ,Fintype.card_fin] at h
  apply h.trans
  refine Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le)) ?_)) ?_)) ?_
  all_goals rw [mul_comm];exact blocked_size _ _

end Perimeter

end RankCompetition.NR01.Odd.Cubic

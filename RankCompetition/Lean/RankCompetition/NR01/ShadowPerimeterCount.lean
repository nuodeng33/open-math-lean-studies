module

public import RankCompetition.NR01.ShadowPerimeterLarge

/-!
# Counting the exceptional positions around a visible pair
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

def blocked (X : Finset (Fin n)) (m : ℕ) :=
  Restricted.coveredBy (X.image (fun x => x - (m:Fin n))) (2*m+1)

theorem blocked_size (X : Finset (Fin n)) (m : ℕ) :
    (blocked X m).card ≤ X.card * (2*m+1) :=
  (Restricted.cover_size _ _).trans (Nat.mul_le_mul_right _ card_image_le)

theorem outside {X : Finset (Fin n)} {m : ℕ} (h : i ∉ blocked X m)
    (k : ℕ) (hk : k ≤ m) : i+(k:Fin n) ∉ X ∧ i-(k:Fin n) ∉ X := by
  constructor
  · intro he
    apply Restricted.within h (mem_image.mpr ⟨_,he,rfl⟩) (m-k) (by omega)
    rw [Nat.cast_sub hk]
    abel
  intro he
  apply Restricted.within h (mem_image.mpr ⟨_,he,rfl⟩) (m+k) (by omega)
  rw [Nat.cast_add]
  abel

theorem local_count (hn : 35 ≤ n) (hd : d ≤ 7) (hk : r+1-d ≤ 7)
    (hw : F.PairWide)
    (hcap : ∀ U : Finset (Fin r), U.card = d+1 → (F.block U).card ≤ 5)
    (hall : ∀ i, F.regular i) {X Y Z : Finset (Fin n)}
    (hx : ∀ i ∉ X, F.ready i) (hy : ∀ i ∉ Y, i ∉ Z → F.dual.ready i)
    (hz : ∀ i ∉ Z, F.dual.regular i) :
    n ≤ 2*X.card + 5*Y.card + 19*Z.card := by
  have hsub : (univ : Finset (Fin n)) ⊆
      X ∪ X.image (· - 1) ∪ blocked Y 2 ∪ blocked Z 9 := by
    intro i _
    by_contra he
    simp only [mem_union,not_or] at he
    obtain ⟨⟨⟨hl,hr⟩,hy'⟩,hz'⟩ := he
    have hi : i+1 ∉ X := fun h => hr (mem_image.mpr ⟨_,h,add_sub_cancel_right _ _⟩)
    have hc : F.Clear i := by
      refine ⟨hall,hx _ hl,hx _ hi,?_,?_⟩
      · intro k h
        obtain ⟨h₁,h₂⟩ := outside hy' k h
        obtain ⟨h₃,h₄⟩ := outside hz' k (by omega)
        exact ⟨hy _ h₁ h₃,hy _ h₂ h₄⟩
      intro k h
      obtain ⟨h₁,h₂⟩ := outside hz' k h
      exact ⟨hz _ h₁,hz _ h₂⟩
    obtain ⟨U,hu,hle⟩ := F.large hn hd hk hc hw
    exact (show 5 < (F.block U).card from hle).not_ge (hcap U hu)
  have h := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_univ,Fintype.card_fin] at h
  apply h.trans
  apply Nat.add_le_add
  · apply (card_union_le _ _).trans
    apply Nat.add_le_add
    · rw [two_mul]
      exact (card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le)
    rw [mul_comm]
    exact blocked_size _ _
  rw [mul_comm]
  exact blocked_size _ _

end Perimeter

end RankCompetition.NR01.Odd.Cubic

module

public import RankCompetition.NR01.TransferCovers
public import RankCompetition.NR01.TransferCorners
public import Mathlib.Combinatorics.SetFamily.LYM

/-! A menu of dictionaries can cover at most the sum of the
individual capacities. Use the better of the interval and antichain
bounds separately for each dictionary. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset Module
open scoped Classical

namespace RankCompetition.NR01.Transfer

variable {n r : ℕ} {u : Fin n → Fin r → ℝ} {v : Fin r → Fin n → ℝ}

def places (d : ℕ) := min (d.choose (d/2)) ⌊goldenRatio ^ d⌋₊

theorem letters_sperner (hn : 3 ≤ n) (hu : ∀ i k, 0 ≤ u i k) (hv : ∀ k j, 0 ≤ v k j)
    (he : ∀ i j, slack n i j = ∑ k, u i k * v k j)
    {B : Finset (Fin r)} {W : Finset (Fin n)}
    (hw : ∀ j ∈ W, ∀ k ∉ B, v k j = 0) : W.card ≤ places B.card := by
  apply le_min
  · let A := fun j => univ.filter fun k => v k j = 0
    have ha := masks_of_factors hu hv he
    have hm : Masks u v A := by
      intro i k
      refine ⟨?_,fun h => (mem_filter.mp h).2⟩
      exact fun h => (ha i k).1 (fun he => h (mem_filter.mpr ⟨mem_univ _,(ha i k).2 he⟩))
    let f := fun x : W => univ.filter fun i : B => v i.val x.val = 0
    have hf (x y : W) (h : f x ⊆ f y) : x = y := by
      apply Subtype.ext
      apply hm.inj hn he
      intro k hk
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      by_cases hb : k ∈ B
      · have hu' : (⟨k,hb⟩ : B) ∈ f x :=
          mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hk).2⟩
        exact (mem_filter.mp (h hu')).2
      exact hw _ y.property k hb
    have hi : Function.Injective f := fun x y h => hf x y (by rw [h])
    have hs : IsAntichain (· ⊆ ·) (↑(univ.image f) : Set (Finset B)) := by
      intro a ha b hb hne h
      obtain ⟨x,_,rfl⟩ := mem_image.mp ha
      obtain ⟨y,_,rfl⟩ := mem_image.mp hb
      exact hne (congrArg f (hf x y h))
    have ht := hs.sperner
    rw [card_image_of_injective _ hi,card_univ,Fintype.card_coe,Fintype.card_coe] at ht
    exact ht
  exact Nat.le_floor (letters_count hn hu hv he hw)

theorem cover_places (hn : 3 ≤ n) (hu : ∀ i k, 0 ≤ u i k) (hv : ∀ k j, 0 ≤ v k j)
    (he : ∀ i j, slack n i j = ∑ k, u i k * v k j)
    {S : Finset (Finset (Fin r))}
    (hs : ∀ j, ∃ B ∈ S, ∀ k ∉ B, v k j = 0) :
    n ≤ ∑ B ∈ S, places B.card := by
  let W := fun B : Finset (Fin r) => univ.filter fun j => ∀ k ∉ B, v k j = 0
  have ha : univ ⊆ S.biUnion W := by
    intro j _
    obtain ⟨B,hb,hw⟩ := hs j
    exact mem_biUnion.mpr ⟨B,hb,mem_filter.mpr ⟨mem_univ _,hw⟩⟩
  have hh : n ≤ ∑ B ∈ S, (W B).card := by
    simpa using (card_le_card ha).trans card_biUnion_le
  exact hh.trans (sum_le_sum fun _ _ =>
    letters_sperner hn hu hv he (fun _ hw => (mem_filter.mp hw).2))

open RankCompetition.NR01.Odd Odd.Gon

theorem representations_places (p : Pair n r) (hn : 3 ≤ n)
    {S : Finset (Finset (Fin r))} (hs : ∀ i, ∃ B ∈ S, Represents p i B) :
    n ≤ ∑ B ∈ S, places B.card := by
  unfold Represents at hs
  choose B hb z hnz hf he using hs
  refine cover_places (u := fun i => p.H i.rev) (v := fun k j => z j k)
    hn (fun i => p.h_nn i.rev) (fun k j => hnz j k) ?_ (fun j => ⟨B j,hb j,hf j⟩)
  intro i j
  change slack n i j = p.flip.image (z j) i.rev
  rw [he,column,← rev_entry,Fin.rev_rev]

end RankCompetition.NR01.Transfer

module

public import RankCompetition.NR01.TransferGolden
public import RankCompetition.NR01.TransferSigns
public import RankCompetition.NR01.OddDual

/-! Count the polygon positions that can be reached using a
specified subset of columns of a dictionary. The subsets can overlap. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset Module
open scoped Classical

namespace RankCompetition.NR01.Transfer

variable {n r : ℕ} {u : Fin n → Fin r → ℝ} {v : Fin r → Fin n → ℝ}

theorem letters_count (hn : 3 ≤ n) (hu : ∀ i k, 0 ≤ u i k) (hv : ∀ k j, 0 ≤ v k j)
    (he : ∀ i j, slack n i j = ∑ k, u i k * v k j)
    {B : Finset (Fin r)} {W : Finset (Fin n)}
    (hw : ∀ j ∈ W, ∀ k ∉ B, v k j = 0) : (W.card : ℝ) ≤ goldenRatio ^ B.card := by
  let A := fun j => univ.filter fun k => v k j = 0
  have ha := masks_of_factors hu hv he
  have hm : Masks u v A := by
    intro i k
    refine ⟨?_,fun h => (mem_filter.mp h).2⟩
    exact fun h => (ha i k).1 (fun he => h (mem_filter.mpr ⟨mem_univ _,(ha i k).2 he⟩))
  have hrev := (hm.reversible hn hv he).restrict W
  have hh (x : W) (k) (hk : k ∉ B) : k ∈ A x.val :=
    mem_filter.mpr ⟨mem_univ _,hw _ x.property _ hk⟩
  have hr := hrev.on_labels (B := B) (fun x y k hk =>
    ⟨fun _ => hh y k hk,fun _ => hh x k hk⟩)
  simpa only [Fintype.card_coe] using hr.golden (B := B) (fun _ => inter_subset_right)

theorem cover_count (hn : 3 ≤ n) (hu : ∀ i k, 0 ≤ u i k) (hv : ∀ k j, 0 ≤ v k j)
    (he : ∀ i j, slack n i j = ∑ k, u i k * v k j)
    {S : Finset (Finset (Fin r))}
    (hs : ∀ j, ∃ B ∈ S, ∀ k ∉ B, v k j = 0) :
    (n : ℝ) ≤ ∑ B ∈ S, goldenRatio ^ B.card := by
  let W := fun B : Finset (Fin r) => univ.filter fun j => ∀ k ∉ B, v k j = 0
  have ha : univ ⊆ S.biUnion W := by
    intro j _
    obtain ⟨B,hb,hw⟩ := hs j
    exact mem_biUnion.mpr ⟨B,hb,mem_filter.mpr ⟨mem_univ _,hw⟩⟩
  have hh : n ≤ ∑ B ∈ S, (W B).card := by
    simpa using (card_le_card ha).trans card_biUnion_le
  have hu' : (n:ℝ) ≤ ∑ B ∈ S, ((W B).card:ℝ) := by exact_mod_cast hh
  exact hu'.trans (sum_le_sum fun _ _ =>
    letters_count hn hu hv he (fun _ hw => (mem_filter.mp hw).2))

open RankCompetition.NR01.Odd Odd.Gon

def Represents (p : Pair n r) (i : Fin n) (B : Finset (Fin r)) :=
  ∃ z, (∀ k, 0 ≤ z k) ∧ (∀ k ∉ B, z k = 0) ∧ p.flip.image z = column i

theorem representations_bound (p : Pair n r) (hn : 3 ≤ n)
    {S : Finset (Finset (Fin r))} (hs : ∀ i, ∃ B ∈ S, Represents p i B) :
    (n:ℝ) ≤ ∑ B ∈ S, goldenRatio ^ B.card := by
  unfold Represents at hs
  choose B hb z hnz hf he using hs
  refine cover_count (u := fun i => p.H i.rev) (v := fun k j => z j k)
    hn (fun i => p.h_nn i.rev) (fun k j => hnz j k) ?_ (fun j => ⟨B j,hb j,hf j⟩)
  intro i j
  change slack n i j = p.flip.image (z j) i.rev
  rw [he,column,← rev_entry,Fin.rev_rev]

end RankCompetition.NR01.Transfer

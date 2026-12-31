import SymSixSpectrum

namespace SymCost
open Finset

def positives (x : Vec 6) := #(fibre x 1)
variable {x : Vec 6} {r D k : ℕ} {w : Common 6 3 r D k}

theorem positive_flip (h : Binary x) : positives x + positives (-x) = 6 := by
  rw [positives,positives,neg_fibre]
  exact fibre_pair h

theorem represent (h : Binary x) : x = vector (fibre x 1) := by
  funext i
  rcases h i with e|e <;> norm_num [vector,e]

theorem single_signs (hs : Single x) :
    positives x = 0 ∨ positives x=1 ∨ positives x=5 ∨ positives x=6 := by
  obtain ⟨v,i,h⟩ := hs
  unfold positives
  by_cases hv : v=1
  · have hh : (fibre x 1)ᶜ ⊆ {i} := by
      intro j hj
      rw [mem_singleton]
      by_contra e
      exact mem_compl.mp hj (mem_fibre.mpr ((h _ e).trans hv))
    have hc := card_le_card hh
    rw [card_compl,Fintype.card_fin,card_singleton] at hc
    have hu : #(fibre x 1)≤6 := by simpa using card_le_univ (fibre x 1)
    omega
  · have hh : fibre x 1 ⊆ {i} := by
      intro j hj
      rw [mem_singleton]
      by_contra e
      exact hv ((h _ e).symm.trans (mem_fibre.mp hj))
    have hc := card_le_card hh
    rw [card_singleton] at hc
    omega

theorem site_sum (hs : Single x) (hb : Binary x) :
    ∑ i,x i = (if positives x=5 then (8:ℚ) else 0) +
       (if positives x=6 then 10 else 0) - (if positives x=0 then 2 else 0) - 4 := by
  have he : ∑ i,x i=2*(positives x:ℚ)-6 := by
    have hh := vector_sum (fibre x 1) univ
    rw [← represent hb,univ_inter,card_univ,Fintype.card_fin] at hh
    norm_num at hh
    exact hh
  rw [he]
  rcases single_signs hs with h|h|h|h <;> norm_num [h]

theorem site_charge (hs : Single x) (hb : Binary x) :
    score x firstHalf ≤ 2-(if positives x=6 then (2:ℚ) else 0) -
      (if positives x=0 then (2:ℚ) else 0) := by
  have hp : firstHalf ∈ cloud 6 3 := cloud_iff.mpr (by decide)
  have he : score x firstHalf=2*(2*(#(firstHalf ∩ fibre x 1):ℚ)-positives x) := by
    have hh := corner_score (fibre x 1) rfl hp
    rw [← represent hb] at hh
    exact hh
  have hi : (#(firstHalf ∩ fibre x 1):ℚ) ≤ 3 := by
    exact_mod_cast (card_le_card inter_subset_left).trans (cloud_iff.mp hp).le
  have hj : (#(firstHalf ∩ fibre x 1):ℚ) ≤ positives x := by
    exact_mod_cast card_le_card inter_subset_right
  rw [he]
  rcases single_signs hs with e|e|e|e <;> rw [e] at hj ⊢ <;>
    norm_num only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,↓reduceIte] at hj ⊢ <;>
    linarith only [hi,hj]

theorem extreme_plain (hb : Binary x) (he : positives x=0 ∨ positives x=6) : Plain x := by
  rcases he with h|h
  · have hx : fibre x 1=∅ := card_eq_zero.mp h
    exact ⟨-1,fun i => (hb i).resolve_left (fun e => by
      have hg := mem_fibre.mpr e
      rw [hx] at hg
      simp at hg)⟩
  · have hx : fibre x 1=univ := eq_of_subset_of_card_le (subset_univ _)
      (by rw [card_univ,Fintype.card_fin];exact h.ge)
    exact ⟨1,fun i => mem_fibre.mp (by rw [hx];exact mem_univ _)⟩

theorem extreme_even (hw : Uniform w) (hb : ∀ i, Binary (w.row i)) :
    #(population w (fun x => positives x=0))=#(population w (fun x => positives x=6)) := by
  obtain ⟨ρ,hρ⟩ := hw.opp
  apply same_card ρ
  intro j
  rw [hρ]
  have := positive_flip (hb j)
  omega

end SymCost

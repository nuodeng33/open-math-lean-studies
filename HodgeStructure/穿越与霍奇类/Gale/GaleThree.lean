import GaleEnergy

open MeasureTheory Set Filter
open scoped Classical
noncomputable section
namespace GaleCharge


variable {I : Type} [Fintype I] (v : I → Vec) (B : I → Block)

theorem forced (hn : ∀ i, v i ≠ 0) (hd : ∀ i j, i ≠ j → det (v i) (v j) ≠ 0)
    (hs : ∑ i, (B i).drift • v i = 0) (he : ∃ i, (B i).drift ≠ 0) :
    3 ≤ (survivors B).card := by
  classical
  let s := survivors B
  have mem (i : I) : i ∈ s ↔ (B i).drift ≠ 0 := by simp [s, survivors]
  have eq : ∑ i ∈ s, (B i).drift • v i = 0 := by
    rw [← hs]
    refine Finset.sum_subset (Finset.subset_univ s) ?_
    intro i _ hi
    have hh := not_ne_iff.mp (mt (mem i).mpr hi)
    rw [hh, zero_smul]
  obtain ⟨i, hi⟩ := he
  have hpos : 0 < s.card := Finset.card_pos.mpr ⟨i,(mem i).mpr hi⟩
  change 3 ≤ s.card
  by_contra hn3
  rcases (show s.card = 1 ∨ s.card = 2 by omega) with h|h
  · obtain ⟨j,hj⟩ := Finset.card_eq_one.mp h
    have hj' := (mem j).mp (by simp [hj])
    rw [hj, Finset.sum_singleton] at eq
    have h1 : (B j).drift * (v j).1 = 0 := by
      simpa using congrArg Prod.fst eq
    have h2 : (B j).drift * (v j).2 = 0 := by
      simpa using congrArg Prod.snd eq
    exact hn j (Prod.ext ((mul_eq_zero.mp h1).resolve_left hj')
      ((mul_eq_zero.mp h2).resolve_left hj'))
  · obtain ⟨j,k,hjk,hpair⟩ := Finset.card_eq_two.mp h
    have hj' := (mem j).mp (by simp [hpair])
    rw [hpair, Finset.sum_pair hjk] at eq
    have ha : (B j).drift * (v j).1 + (B k).drift * (v k).1 = 0 := by
      simpa using congrArg Prod.fst eq
    have hb : (B j).drift * (v j).2 + (B k).drift * (v k).2 = 0 := by
      simpa using congrArg Prod.snd eq
    apply mul_ne_zero hj' (hd j k hjk)
    unfold det
    calc
      _ = ((B j).drift * (v j).1 + (B k).drift * (v k).1) * (v k).2 -
          ((B j).drift * (v j).2 + (B k).drift * (v k).2) * (v k).1 := by ring
      _ = 0 := by rw [ha,hb]; ring

theorem three_directions
    (hn : ∀ i, v i ≠ 0) (hd : ∀ i j, i ≠ j → det (v i) (v j) ≠ 0)
    (hs : ∑ i, (B i).drift • v i = 0) (he : ∃ i, (B i).drift ≠ 0)
    (ht : ∀ᵐ x ∂μ, (trace v B x)^2 = 1/4) :
    (survivors B).card = 3 ∧ ∀ i, (B i).simple := by
  have hf := forced v B hn hd hs he
  obtain ⟨h1,h2⟩ := saturation v B hn hd ht
  exact ⟨le_antisymm h1 hf,h2 hf⟩

end GaleCharge

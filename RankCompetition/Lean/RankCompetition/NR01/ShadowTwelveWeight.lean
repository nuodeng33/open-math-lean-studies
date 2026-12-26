module

public import RankCompetition.NR01.ShadowCombinedCost

/-!
# Pair coverage at four below the twelve-label maximum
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

variable {r d : ℕ} {W : Submodule ℝ (Fin r → ℝ)} {b : Fin r → ℝ}

theorem twelve_weight {I : Type*} [Fintype I] {W : Submodule ℝ (I → ℝ)} {b : I → ℝ}
    (hg : Generic W b) {d : ℕ} (hd : finrank ℝ W = d)
    (hr : Fintype.card I = 12) (i : I) :
    (d = 6 → 2 * through W b 3 i + 11 * through W b 1 i ≤ 11 * through W b 2 i) ∧
    (d = 7 → 2 * through W b 3 i + 66 * through W b 1 i ≤ 16 * through W b 2 i) := by
  have hhi : through W b 2 i ≤ 11 := by
    rw [through_two]
    have he : adjacent W b i ⊆ univ.erase i := by
      intro j hj
      exact mem_erase.mpr ⟨(mem_filter.mp hj).2.1,mem_univ _⟩
    refine (card_le_card he).trans ?_
    rw [card_erase_of_mem (mem_univ _),card_univ,hr]
  have hlo : 0 < through W b 1 i → d-1 ≤ through W b 2 i := by
    intro hp
    obtain ⟨S,hS⟩ := card_pos.mp hp
    obtain ⟨hs,hi⟩ := mem_filter.mp hS
    obtain ⟨_,x,hx⟩ := mem_faces.mp hs
    have hm : (active x.val).erase i ⊆ adjacent W b i := by
      intro j hj
      obtain ⟨ne,hja⟩ := mem_erase.mp hj
      exact mem_filter.mpr ⟨mem_univ _,ne,x,hx hi,hja⟩
    rw [through_two]
    refine le_trans ?_ (card_le_card hm)
    rw [card_erase_of_mem (hx hi), (hg.basis x.property).card, hd]

  have hu := through_one W b i
  have ht := through_three W b i
  let j := through W b 2 i
  have hj : j ≤ 11 := hhi
  change through W b 3 i ≤ j.choose 2 at ht
  change 0 < through W b 1 i → d-1 ≤ j at hlo
  suffices (d = 6 → 2 * through W b 3 i + 11 * through W b 1 i ≤ 11 * j) ∧
      (d = 7 → 2 * through W b 3 i + 66 * through W b 1 i ≤ 16 * j) from this
  generalize hj' : j = k at hj hlo ht ⊢
  interval_cases k <;> norm_num [Nat.choose_two_right] at ht <;> omega

theorem four_pair {Q : Submodule ℝ (Fin 12 → ℝ)} {c : Fin 12 → ℝ}
    (hQ : NoRay Q) (hc : Generic Q c) (hd : finrank ℝ Q = d) (hw : d = 6 ∨ d = 7)
    (hv : 108 ≤ Fintype.card (Points Q c)) :
    Fintype.card (Points Q c) ≤ 112 ∧ PairCover Q c ∧
      (112 ≤ Fintype.card (Points Q c) → num Q c 3 = Nat.choose 12 3) := by
  by_cases h : 109 ≤ Fintype.card (Points Q c)
  · rcases hw with rfl|rfl
    · exact twelve_six_cap hc hQ hd h
    exact twelve_seven_cap hc hQ hd h
  refine ⟨by omega,cover_of_triples (by decide) ?_,fun _ => by omega⟩
  rw [show Nat.choose 12 3 = 220 by decide]
  have h₁ := num_le Q c 1
  rw [Fintype.card_fin,Nat.choose_one_right] at h₁
  have hw' := twelve_weight hc hd (Fintype.card_fin _)
  rcases hw with rfl|rfl
  · have he := hc.six_count hQ hd
    have hsum := sum_le_sum (s := (univ : Finset (Fin 12))) (fun i _ => (hw' i).1 rfl)
    rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,through_sum,through_sum,
      through_sum] at hsum
    omega
  have he := hc.seven_count hQ hd
  have hz : num Q c 0 = 1 := by
    obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card (Points Q c) by omega)
    have hpos : 0 < num Q c 0 :=
      card_pos.mpr ⟨∅,mem_faces.mpr ⟨rfl,x,empty_subset _⟩⟩
    have h := num_le Q c 0
    rw [Nat.choose_zero_right] at h
    omega
  have hsum := sum_le_sum (s := (univ : Finset (Fin 12))) (fun i _ => (hw' i).2 rfl)
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,through_sum,through_sum,
    through_sum] at hsum
  have hi := incidence Q c 1
  rw [Fintype.card_fin] at hi
  norm_num at hi
  omega

end RankCompetition.NR01.Odd.Cubic

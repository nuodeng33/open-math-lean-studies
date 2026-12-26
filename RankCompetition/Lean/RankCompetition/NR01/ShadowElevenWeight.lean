module

public import RankCompetition.NR01.ShadowSplitCount

/-!
# Pair coverage from order seventy-four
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

variable {Q : Submodule ℝ (Fin 11 → ℝ)} {c : Fin 11 → ℝ}

theorem eleven_weight {I : Type*} [Fintype I] {W : Submodule ℝ (I → ℝ)} {b : I → ℝ}
    (hg : Generic W b) (hd : finrank ℝ W = 6)
    (hr : Fintype.card I = 11) (i : I) :
    2 * through W b 3 i + 10 * through W b 1 i ≤ 10 * through W b 2 i := by
  have hhi : through W b 2 i ≤ 10 := by
    rw [through_two]
    have he : adjacent W b i ⊆ univ.erase i := by
      intro j hj
      exact mem_erase.mpr ⟨(mem_filter.mp hj).2.1,mem_univ _⟩
    refine (card_le_card he).trans ?_
    rw [card_erase_of_mem (mem_univ _),card_univ,hr]
  have hlo : 0 < through W b 1 i → 5 ≤ through W b 2 i := by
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
  have aux (j : ℕ) (hle : j ≤ 10) (hlo' : 0 < through W b 1 i → 5 ≤ j) :
      2 * j.choose 2 + 10 * through W b 1 i ≤ 10 * j := by
    have := through_one W b i
    interval_cases j <;> norm_num [Nat.choose_two_right] <;> omega
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (through_three W b i)) _).trans
    (aux _ hhi hlo)

theorem eleven_cap (hc : Generic Q c) (hQ : NoRay Q) (hd : finrank ℝ Q = 6)
    (hv : 74 ≤ Fintype.card (Points Q c)) :
    Fintype.card (Points Q c) ≤ 77 ∧ PairCover Q c ∧
      (77 ≤ Fintype.card (Points Q c) → num Q c 3 = Nat.choose 11 3) := by
  obtain ⟨hm,hf⟩ := hc.six_bound hQ (Fintype.card_fin _) hd
  refine ⟨hm,cover_of_triples (by decide) ?_,hf⟩
  have he := hc.six_count hQ hd
  have hsum := sum_le_sum (s := (univ : Finset (Fin 11)))
    (fun i _ => eleven_weight hc hd (Fintype.card_fin _) i)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,through_sum,through_sum,
    through_sum] at hsum
  have h₁ := num_le Q c 1
  rw [Fintype.card_fin,Nat.choose_one_right] at h₁
  rw [show Nat.choose 11 3 = 165 by decide]
  omega

end RankCompetition.NR01.Odd.Cubic

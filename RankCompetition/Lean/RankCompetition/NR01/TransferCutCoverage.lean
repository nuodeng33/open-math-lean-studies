module

public import RankCompetition.NR01.TransferCutHarmonics

/-! When a cut has only two overlap dimensions on one side,
both label groups are simultaneously used at almost every
position on the opposite side. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Module
open scoped Classical

namespace RankCompetition.NR01.Transfer.Cuts
open RankCompetition.NR01.Odd Odd.Gon Fibers

variable {n r : ℕ}

lemma overlap_compl (p : Pair n r) (B : Finset (Fin r)) :
    overlap p Bᶜ = overlap p B := by
  rw [overlap,overlap,compl_compl,inf_comm]

theorem rank_and_absent (p : Pair n r) (B : Finset (Fin r)) (hn : 3 ≤ n)
    (hm : Exact n r) (hb : 3 ≤ B.card) (hc : overlap p B ≤ 2) :
    rowRank p B + (absent p B).card ≤ 3 + overlap p B := by
  have hp := inside_pos p B hn hm hb hc
  have hu := section_zero_bound p B hn
  have hh := row_parts p B hn
  have hs := extra_dim_le p B
  omega

theorem meet_most (p : Pair n r) (B : Finset (Fin r)) (hn : 3 ≤ n)
    (hm : Exact n r) (hb : 3 ≤ B.card) (hc : overlap p B ≤ 2) :
    (absent p B).card ≤ overlap p B := by
  have hh := rank_and_absent p B hn hm hb hc
  have ht := rank_three p B hm hb
  omega

variable [NeZero n]

theorem absent_sum (p : Pair n r) (B : Finset (Fin r))
    (hn : 3 ≤ n) (hm : Exact n r) (hr : r < prediction n)
    (ha : 3*B.card ≤ 2*r) (hb : 3*Bᶜ.card ≤ 2*r) (hc : overlap p B ≤ 2) :
    (absent p B).card + (absent p Bᶜ).card ≤ 3 := by
  have h₇ : 7 ≤ r := by
    by_contra! he
    exact hr.not_ge (six_small p hn (by omega))
  have hsum : B.card + Bᶜ.card = r := by rw [card_add_card_compl,Fintype.card_fin]
  have h₁ := rank_and_absent p B hn hm (by omega) hc
  have h₂ := rank_and_absent p Bᶜ hn hm (by omega) (by rwa [overlap_compl])
  rw [overlap_compl] at h₂
  have hh := rank_seven p B hn hr ha hb
  omega

theorem coverage (p : Pair n r) (B : Finset (Fin r))
    (hn : 3 ≤ n) (hm : Exact n r) (hr : r < prediction n)
    (ha : 3*B.card ≤ 2*r) (hb : 3*Bᶜ.card ≤ 2*r) (hc : overlap p B ≤ 2) :
    ∃ W : Finset (Fin n), n ≤ W.card+3 ∧ ∀ i ∈ W,
      (∃ k ∈ B, 0 < p.H i k) ∧ (∃ k ∈ Bᶜ, 0 < p.H i k) := by
  have he := (card_union_le _ _).trans (absent_sum p B hn hm hr ha hb hc)
  refine ⟨(absent p B ∪ absent p Bᶜ)ᶜ,by rw [card_compl,Fintype.card_fin];omega,?_⟩
  intro i hi
  have hz (D : Finset (Fin r)) (hz : i ∉ absent p D) : ∃ k ∈ D, 0 < p.H i k := by
    by_contra! ht
    exact hz (mem_filter.mpr
      ⟨mem_univ _,fun k hk => le_antisymm (ht k hk) (p.h_nn _ _)⟩)
  exact ⟨hz B fun h => mem_compl.mp hi (mem_union_left _ h),
    hz Bᶜ fun h => mem_compl.mp hi (mem_union_right _ h)⟩

end RankCompetition.NR01.Transfer.Cuts

module

public import RankCompetition.NR01.TransferCutCoverage

/-! Simultaneous restrictions on all cuts of a minimum-width
witness to failure of the proposed lower bound. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Module
open scoped Classical

namespace RankCompetition.NR01.Transfer.Cuts
open RankCompetition.NR01.Odd Odd.Gon Fibers

variable {n r : ℕ}

structure Restrictions (p : Pair n r) : Prop where
  triple : ∀ B : Finset (Fin r), 3 ≤ B.card → 3 ≤ rowRank p B
  use : ∀ B : Finset (Fin r), 3 ≤ B.card → overlap p B ≤ 2 → (absent p B).card ≤ overlap p B
  rank : ∀ B : Finset (Fin r), 3*B.card ≤ 2*r → 3*Bᶜ.card ≤ 2*r →
    7 ≤ rowRank p B + rowRank p Bᶜ
  cover : ∀ B : Finset (Fin r), 3*B.card ≤ 2*r → 3*Bᶜ.card ≤ 2*r → overlap p B ≤ 2 →
    (absent p B).card + (absent p Bᶜ).card ≤ 3
  split : ∀ B : Finset (Fin r), 3*B.card ≤ 2*r → 3*Bᶜ.card ≤ 2*r →
    overlap p B + overlap p.flip B ≤ 4 →
    (rowRank p B = 3 ∧ rowRank p Bᶜ = 4) ∨ (rowRank p B = 4 ∧ rowRank p Bᶜ = 3)

lemma restricted [NeZero n] (p : Pair n r) (hn : 3 ≤ n)
    (hm : Exact n r) (hr : r < prediction n) : Restrictions p :=
  ⟨fun B => rank_three p B hm,fun B => meet_most p B hn hm,
    fun B => rank_seven p B hn hr,fun B => absent_sum p B hn hm hr,
    fun B => seven_split p B hn hm hr⟩

theorem minimal_witness (hn : 3 ≤ n) (h : Factors (slack n) r) (hr : r < prediction n) :
    ∃ s ≤ r, 7 ≤ s ∧ Exact n s ∧ ∃ p : Pair n s, Restrictions p ∧ Restrictions p.flip := by
  let _ : NeZero n := ⟨by omega⟩
  have he : ∃ s, Factors (slack n) s := ⟨r,h⟩
  let s := Nat.find he
  have hs : s ≤ r := Nat.find_min' he h
  have hm : Exact n s := ⟨Nat.find_spec he,fun _ h' => Nat.find_min' he h'⟩
  obtain ⟨p⟩ := Pair.of_factors hn (show Factors (slack n) s from hm.1)
  have h₇ : 7 ≤ s := by
    by_contra! hh
    exact hr.not_ge ((six_small p hn (by omega)).trans hs)
  exact ⟨s,hs,h₇,hm,p,restricted p hn hm (hs.trans_lt hr),restricted p.flip hn hm (hs.trans_lt hr)⟩

end RankCompetition.NR01.Transfer.Cuts

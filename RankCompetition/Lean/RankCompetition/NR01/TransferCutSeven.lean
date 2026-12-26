module

public import RankCompetition.NR01.TransferCutDual

/-! Both directions of the cut must survive reduction modulo the
polygon span. Thus the two partial products require total ordinary
rank at least seven. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Module
open scoped Classical

namespace RankCompetition.NR01.Transfer.Cuts
open RankCompetition.NR01.Odd Odd.Gon Fibers

variable {n r : ℕ} [NeZero n]

lemma extra_two (p : Pair n r) (B : Finset (Fin r))
    (hn : 4 ≤ n) (hc : allowance B.card Bᶜ.card < n) :
    2 ≤ finrank ℝ (extra p B) := by
  obtain ⟨φ,hφ,ψ,hψ,_,hu⟩ := two_tests hn (partialRow p B)
  by_contra! h
  obtain ⟨v,hv⟩ := finrank_le_one_iff.mp (Nat.le_of_lt_succ h)
  let a := evaluate (partialRow p B) φ
  let b := evaluate (partialRow p B) ψ
  obtain ⟨s,hs⟩ := hv ⟨a,Submodule.mem_map.mpr ⟨φ,hφ,rfl⟩⟩
  obtain ⟨t,ht⟩ := hv ⟨b,Submodule.mem_map.mpr ⟨ψ,hψ,rfl⟩⟩
  have he (i) : s*v.val i = a i := congrArg (fun y : extra p B => y.val i) hs
  have hf (i) : t*v.val i = b i := congrArg (fun y : extra p B => y.val i) ht
  have hl (u w : ℝ) (hz : ∀ i, u*a i+w*b i = 0) : u = 0 ∧ w = 0 := by
    by_contra! hne
    have h₁ : u ≠ 0 ∨ w ≠ 0 := by tauto
    have h₂ : univ ⊆ loss a b u w := fun i _ => mem_filter.mpr ⟨mem_univ _,hz i⟩
    have hh := (card_le_card h₂).trans (on_line hn (hu u w h₁))
    rw [card_univ,Fintype.card_fin] at hh
    exact hc.not_ge hh
  have hz := (hl t (-s) (fun i => by rw [← he i,← hf i];ring)).1
  exact one_ne_zero (hl 0 1 (fun i => by simp [← hf i,hz])).2

lemma forced_extra (p : Pair n r) (B : Finset (Fin r)) (hn : 3 ≤ n)
    (hr : r < prediction n) (ha : 3*B.card ≤ 2*r) (hb : 3*Bᶜ.card ≤ 2*r) :
    2 ≤ finrank ℝ (extra p B) := by
  have h₇ : 7 ≤ r := by
    by_contra! he
    exact hr.not_ge (six_small p hn (by omega))
  have h₄ : 4 ≤ n := by
    by_contra! he
    have : n = 3 := by omega
    rw [this,show prediction 3 = 3 by decide] at hr
    omega
  exact extra_two p B h₄ (allowance_lt hn hr ha hb h₇)

theorem rank_seven (p : Pair n r) (B : Finset (Fin r)) (hn : 3 ≤ n)
    (hr : r < prediction n) (ha : 3*B.card ≤ 2*r) (hb : 3*Bᶜ.card ≤ 2*r) :
    7 ≤ rowRank p B + rowRank p Bᶜ := by
  rw [rank_formula p B hn]
  have h₁ := forced_extra p B hn hr ha hb
  have h₂ : 2 ≤ finrank ℝ (shared p B) :=
    (forced_extra p.flip B hn hr ha hb).trans
      (Submodule.finrank_mono (extra_le_mutual p.flip B))
  omega

theorem rank_six_lower (p : Pair n r) (B : Finset (Fin r)) (hn : 3 ≤ n)
    (ha : 3*B.card ≤ 2*r) (hb : 3*Bᶜ.card ≤ 2*r)
    (h : rowRank p B + rowRank p Bᶜ ≤ 6) : prediction n ≤ r := by
  by_contra! hr
  exact h.not_gt (rank_seven p B hn hr ha hb)

end RankCompetition.NR01.Transfer.Cuts

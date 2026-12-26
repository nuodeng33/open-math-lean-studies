module

public import RankCompetition.NR01.TransferCutInterval
public import RankCompetition.NR01.TransferCutSeven

/-! In a minimum factorization, no block with at least three
labels can have partial product of rank at most two. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Module
open scoped Classical

namespace RankCompetition.NR01.Transfer.Cuts
open RankCompetition.NR01.Odd Odd.Gon Fibers

variable {n r s : ℕ}

lemma append_terms (p : Pair n r) (D : Finset (Fin r))
    {M : Fin n → Fin n → ℝ} (hm : Factors M s) :
    Factors (fun i => M i + partialRow p D i) (s+D.card) := by
  induction D using Finset.induction_on with
  | empty => simpa [partialRow] using hm
  | @insert k D hk ih =>
    rw [card_insert_of_notMem hk,← Nat.add_assoc]
    apply ih.prepend (fun i => p.U i k) (fun j => p.H j k)
      (fun _ => p.u_nn _ _) (fun _ => p.h_nn _ _)
    intro i j
    simp only [partialRow,sum_insert hk,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring

lemma replace (p : Pair n r) (B : Finset (Fin r))
    (hm : Factors (partialRow p B) s) : Factors (slack n) (s+Bᶜ.card) := by
  obtain ⟨u,v,hu,hv,he⟩ := append_terms p Bᶜ hm
  refine ⟨fun i => u i.rev,v,fun _ => hu _,hv,?_⟩
  intro i j
  rw [← he]
  change slack n i j = (partialRow p B i.rev + partialRow p Bᶜ i.rev) j
  rw [partial_add]
  change slack n i j = G j i.rev
  rw [Gon.symm,← rev_entry,Fin.rev_rev]

lemma partial_nonneg (p : Pair n r) (B : Finset (Fin r)) (i j) :
    0 ≤ partialRow p B i j := by
  simp only [partialRow,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact sum_nonneg fun _ _ => mul_nonneg (p.u_nn _ _) (p.h_nn _ _)

theorem rank_three (p : Pair n r) (B : Finset (Fin r)) (hm : Exact n r)
    (hb : 3 ≤ B.card) : 3 ≤ rowRank p B := by
  by_contra! he
  have ht := replace p B (two_terms _ (row_mem p B) (partial_nonneg p B)
    (show finrank ℝ (rows p B) ≤ 2 from Nat.le_of_lt_succ he))
  have hu : r ≤ 2+Bᶜ.card := hm.2 ht
  have hc : B.card + Bᶜ.card = r := by rw [card_add_card_compl,Fintype.card_fin]
  omega

variable [NeZero n]

theorem seven_split (p : Pair n r) (B : Finset (Fin r))
    (hn : 3 ≤ n) (hm : Exact n r) (hr : r < prediction n)
    (ha : 3*B.card ≤ 2*r) (hb : 3*Bᶜ.card ≤ 2*r)
    (hcut : overlap p B + overlap p.flip B ≤ 4) :
    (rowRank p B = 3 ∧ rowRank p Bᶜ = 4) ∨
      (rowRank p B = 4 ∧ rowRank p Bᶜ = 3) := by
  have h₇ : 7 ≤ r := by
    by_contra! he
    exact hr.not_ge (six_small p hn (by omega))
  have hc : B.card + Bᶜ.card = r := by rw [card_add_card_compl,Fintype.card_fin]
  have h₁ := rank_three p B hm (by omega)
  have h₂ := rank_three p Bᶜ hm (by omega)
  have hl := rank_seven p B hn hr ha hb
  have hu := rank_upper p B hn
  omega

end RankCompetition.NR01.Transfer.Cuts

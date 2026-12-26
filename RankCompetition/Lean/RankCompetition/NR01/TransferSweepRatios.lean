module

public import RankCompetition.NR01.TransferSweepSpread

/-! A consequence without any rank assumption on the cut. In a
counterexample the common column span on each cut must realize
many distinct ratios of two fixed vectors. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Module Real
open scoped Classical

namespace RankCompetition.NR01.Transfer
open RankCompetition.NR01.Odd Odd.Gon Fibers

variable {n r : ℕ} {p : Pair n r} {B : Finset (Fin r)} {a b : Fin n → ℝ}

def ratios (a b : Fin n → ℝ) := univ.image fun i => b i / a i

lemma Spread.magnitude (hs : Spread p B a b) :
    (n : ℝ) ≤ 4 * (ratios a b).card * goldenRatio^(max B.card Bᶜ.card) := by
  have he := hs.ratio_count univ
  rw [card_univ,Fintype.card_fin] at he
  have ht : (n : ℝ) ≤ (ratios a b).card * (allowance B.card Bᶜ.card : ℝ) := by
    exact_mod_cast he
  apply ht.trans
  rw [mul_assoc,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (allowance_golden _ _) (Nat.cast_nonneg _)

lemma Spread.threshold (hs : Spread p B a b) (hn : 3 ≤ n)
    (hr : r < prediction n) {s : ℕ}
    (h : 7 * max B.card Bᶜ.card + 10*s + 20 ≤ 5*r) :
    2^s < (ratios a b).card := by
  by_contra! ht
  have hp := goldenRatio_pos
  have he : (n : ℝ) ≤ (4 * 2^s) * goldenRatio^(max B.card Bᶜ.card) := by
    apply hs.magnitude.trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by exact_mod_cast ht) (by norm_num)) (by positivity)
  have hv : ((4:ℝ) * 2^s)^10 ≤ 2^(10*s+20) := by
    rw [mul_pow,← pow_mul,mul_comm s 10,pow_add,mul_comm]
    norm_num
  have hw := (pow_le_pow_left₀ (by positivity) he 2).trans (golden_shift hv (by omega))
  exact hr.not_ge (prediction_of_capacity hn (Nat.mul_le_mul (by omega) (by exact_mod_cast hw)))

variable [NeZero n]

theorem necessary_ratios (p : Pair n r) (hn : 3 ≤ n) (hr : r < prediction n)
    (B : Finset (Fin r)) :
    ∃ a b : Fin n → ℝ, a ∈ common p B ∧ b ∈ common p B ∧
      (∀ s t : ℝ, s ≠ 0 ∨ t ≠ 0 → (loss a b s t).card ≤ allowance B.card Bᶜ.card) ∧
      (∀ s : ℕ, 7 * max B.card Bᶜ.card + 10*s + 20 ≤ 5*r →
        2^s < (ratios a b).card) := by
  have h₄ : 4 ≤ n := by
    by_contra! h
    have h₇ : 7 ≤ r := by
      by_contra! he
      exact hr.not_ge (six_small p hn (by omega))
    have : n = 3 := by omega
    rw [this,show prediction 3 = 3 by decide] at hr
    omega
  obtain ⟨a,b,hs⟩ := common_spread p B h₄
  exact ⟨a,b,hs.left,hs.right,hs.zeros,fun _ h => hs.threshold hn hr h⟩

end RankCompetition.NR01.Transfer

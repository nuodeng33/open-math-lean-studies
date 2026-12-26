module

public import RankCompetition.NR01.RefinedSize
public import RankCompetition.NR01.TransferSweepLarge

/-!
Strict separation of the refined rectangle covering number and
nonnegative rank for regular polygon slack matrices. This refutes
the equality in the Future Work conjecture of arXiv 2610.11950v1.
It uses neither the proposed exact rank formula nor a restriction
on the nonnegative factors.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace RankCompetition.NR01.Refined
variable {m n q t k r : ℕ}

open Real Transfer Transfer.Fibers RankCompetition.NR01.Odd

theorem power_bound (hn : 3 ≤ n) (hf : Factors (slack n) r) :
    n^10 ≤ 2^(7*r) := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨p⟩ := Pair.of_factors hn hf
  have hc : n ≤ ⌊goldenRatio^r⌋₊ := by
    have hh := (p.count_le hn).trans (golden_space _ p.dir p.base)
    simpa only [Fintype.card_fin] using hh
  have hp := goldenRatio_pos
  have hw : goldenRatio^10 ≤ 2^7 :=
    (pow_le_pow_left₀ hp.le golden_upper _).trans (by norm_num)
  have ha : (n:ℝ) ≤ goldenRatio^r :=
    (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))
  have hu : (n:ℝ)^10 ≤ (2:ℝ)^(7*r) := by
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) ha 10).trans
    rw [← pow_mul,mul_comm r, pow_mul,pow_mul]
    exact pow_le_pow_left₀ (by positivity) hw r
  exact_mod_cast hu

theorem ordinary_lower (hn : 3 ≤ n) (hf : Factors (slack n) r) :
    10*(Nat.clog 2 n - 1) < 7*r := by
  have hv := Nat.pow_pred_clog_lt_self 2 (show 1 < n by omega)
  have hh := lt_of_lt_of_le (Nat.pow_lt_pow_left hv (by decide : 10 ≠ 0)) (power_bound hn hf)
  rw [← pow_mul,mul_comm _ 10] at hh
  exact (pow_lt_pow_iff_right₀ (show 1 < (2:ℕ) by decide)).mp hh

/-- The threshold is sufficient. It need not be the first failure. -/
theorem gap (hn : 3 ≤ n) (hs : 1043 ≤ Nat.clog 2 n) (hf : Factors (slack n) r) :
    rrcb (slack n) < r := by
  have lo := ordinary_lower hn hf
  have hi := explicit_upper hn
  omega

set_option exponentiation.threshold 1100

theorem three_at_threshold (hn : 2^1042 < n) : 3 ≤ n :=
  (show 3 ≤ 2^2 by decide).trans ((Nat.pow_le_pow_right (by decide : 0 < 2)
    (by decide : 2 ≤ 1042)).trans hn.le)

theorem eventual_gap (hn : 2^1042 < n) (hf : Factors (slack n) r) :
    rrcb (slack n) < r := by
  have hs : 1043 ≤ Nat.clog 2 n := by
    by_contra! h
    exact hn.not_ge ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp (by omega))
  exact gap (three_at_threshold hn) hs hf

theorem separation (hn : 2^1042 < n) :
    ∃ r, Exact n r ∧ rrcb (slack n) < r := by
  have hw : ∃ r, Factors (slack n) r := ⟨_,upper n (three_at_threshold hn)⟩
  exact ⟨Nat.find hw,⟨Nat.find_spec hw,fun _ h => Nat.find_min' hw h⟩,
    eventual_gap hn (Nat.find_spec hw)⟩

end RankCompetition.NR01.Refined

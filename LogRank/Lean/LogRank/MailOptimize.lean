module

public import LogRank.MailStableBits

/-! Balance the two message lengths using a column count on stable blocks. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.Mail
open LogRankConjecture

/-- The only counting input needed below. The rank parameter is any upper
bound on the actual Boolean matrix over the reals. -/
def CountBound : Prop :=
  ∀ {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool} {r : ℕ} {τ : ℝ},
    0 < τ → τ ≤ 1 → (commMatrix f).rank ≤ r →
    Sturdy (Submodule.span ℝ (Set.range (col f))) τ →
    Real.log (Nat.card (Set.range (col f)) : ℝ) ≤ (2:ℝ)^100 * height r / τ

def budget (r : ℕ) := Nat.sqrt (r * height r) + 1

theorem height_le_budget (r : ℕ) : height r ≤ budget r := by
  by_cases hz : r = 0
  · simp [hz,budget,height]
  have hh : height r ≤ r := Nat.log_lt_self _ hz
  exact (Nat.le_sqrt.mpr (Nat.mul_le_mul_right (height r) hh)).trans (Nat.le_succ _)

theorem budget_sq (r : ℕ) : r * height r ≤ budget r * budget r := by
  rw [← sq]
  exact (Nat.lt_succ_sqrt' _).le

variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool} {r m n : ℕ}

theorem tradeoff (hc : CountBound) (hr : (commMatrix f).rank ≤ r)
    (hm : height r ≤ m) (hn : r * height r ≤ n * m) :
    Reply f (2*n + height r) (2^101*m) := by
  have hp : (0:ℝ) < height r := by exact_mod_cast height_pos r
  have hm' : (height r : ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ := hp.trans_le hm'
  let τ := (height r : ℝ) / m
  have ht : 0 < τ := div_pos hp hm₀
  have ht' : τ ≤ 1 := (div_le_one hm₀).mpr hm'
  have ha : τ*r ≤ n := by
    unfold τ
    rw [div_mul_eq_mul_div,mul_comm (height r : ℝ),div_le_iff₀ hm₀]
    exact_mod_cast hn
  rw [show (101:ℕ) = 100+1 by decide,pow_succ',mul_assoc]
  apply of_sturdy_log hr ht ha
  intro A _ g hg hs
  apply (hc ht ht' hg hs).trans
  unfold τ
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  apply le_of_eq
  field_simp

theorem optimized (hc : CountBound) (hr : (commMatrix f).rank ≤ r) :
    Reply f (3 * budget r) (2^101 * budget r) :=
  (tradeoff hc hr (height_le_budget r) (budget_sq r)).mono
    (by have := height_le_budget r; omega) le_rfl

theorem optimized_computes (hc : CountBound) (hr : (commMatrix f).rank ≤ r) :
    Computes f (2^102 * budget r) := by
  apply (computes_iff _).mpr
  apply (optimized hc hr).cost_le.trans
  have h : 1 ≤ budget r := height_pos r |>.trans_le (height_le_budget r)
  omega

theorem optimized_cost (hc : CountBound) (hr : (commMatrix f).rank ≤ r) :
    detCommComplexity f ≤ 2^102 * budget r :=
  (optimized_computes hc hr).cost_le

end LogRank.Mail

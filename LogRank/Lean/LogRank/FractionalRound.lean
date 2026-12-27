module

public import LogRank.Round
public import LogRank.SparseDirection

/-! Rank rounding for any prescribed fractional decrease. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank

open Sparse
variable {r n q g : ℕ} {X Y : Type}

def rankRadius (r g : ℕ) : ℝ := 1 / (4 * ((r : ℝ) + 1) + 1)^(2*g)

theorem rankRadius_pos (r g : ℕ) : 0 < rankRadius r g := by
  unfold rankRadius
  positivity

theorem rankRadius_le (r g : ℕ) : rankRadius r g ≤ 1 := by
  unfold rankRadius
  exact div_le_self zero_le_one (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) r]))

private theorem fractional_budget (hn : 0 < n) (hnr : n ≤ r+1) (hq : n ≤ 2*g*(n-q)) :
    (4*(n:ℝ))^n * rankRadius r g ^ (n-q) < 1 := by
  let a : ℝ := 4 * ((r : ℝ) + 1) + 1
  have ha : 1 ≤ a := by unfold a; linarith [Nat.cast_nonneg (α := ℝ) r]
  have hp : (0:ℝ) < a := zero_lt_one.trans_le ha
  have hx : 4 * (n:ℝ) < a := by
    have : (n:ℝ) ≤ (r:ℝ)+1 := by exact_mod_cast hnr
    unfold a
    linarith
  have h : (4*(n:ℝ))^n < a ^ (2*g*(n-q)) :=
    (pow_lt_pow_left₀ hx (by positivity) hn.ne').trans_le (pow_le_pow_right₀ ha hq)
  change _ * (1 / a^(2*g))^(n-q) < 1
  rw [one_div,inv_pow,← pow_mul,← div_eq_mul_inv,div_lt_one (by positivity)]
  exact h

theorem fractional_gap {M B : Matrix (Fin n) (Fin n) ℝ} (hn : 0 < n) (hnr : n ≤ r+1)
    (hq : n ≤ 2*g*(n-q)) (hm : ∀ i j, M i j = 0 ∨ M i j = 1)
    (hb : B.rank ≤ q) (h : ∀ i j, |M i j - B i j| ≤ rankRadius r g) :
    M.det = 0 := by
  by_contra hd
  have h2 (i j) : |B i j| ≤ 2 := by
    have hr := (abs_le.mp (h i j))
    have hε := rankRadius_le r g
    apply abs_le.mpr
    rcases hm i j with hi | hi <;> constructor <;> linarith
  have h' : ∀ i j, |(M-B) i j| ≤ rankRadius r g := h
  have he := determinant_error_bound h' h2 (rankRadius_pos r g).le (rankRadius_le r g) hb
  rw [add_sub_cancel] at he
  exact (RealMenu.boolean_det_ge_one M hm hd).not_gt (he.trans_lt (fractional_budget hn hnr hq))

theorem rank_round_fraction [Fintype Y] {f : X → Y → Bool} {S : Finset X}
    (hg : 0 < g) (L : Submodule ℝ (Y → ℝ)) (hL : Module.finrank ℝ L ≤ retain g r)
    (h : ∀ x ∈ S, ∃ z ∈ L, dist ((bitMatrix f).row x) z < rankRadius r g) :
    Thin f (retain (2*g) r) S := by
  let n := retain (2*g) r + 1
  have h2 : 0 < 2*g := by omega
  have hn : n ≤ r+1 := by
    apply Nat.succ_le_succ
    apply Nat.le_of_mul_le_mul_left _ h2
    exact (Nat.le_add_right _ r).trans ((le_retain h2).mp le_rfl)
  have hbad : ¬2*g*n+r ≤ 2*g*r :=
    fun h => (Nat.not_succ_le_self _) ((le_retain h2).mpr h)
  have hq : g*retain g r+r ≤ g*r := (le_retain hg).mp le_rfl
  have hcount : n ≤ 2*g*(n-retain g r) := by
    rw [Nat.mul_sub]
    rw [Nat.mul_assoc 2 g,Nat.mul_assoc 2 g] at hbad
    rw [Nat.mul_assoc 2 g,Nat.mul_assoc 2 g]
    omega
  exact rank_round_of_det
    (fun _ _ hm hb he => fractional_gap (Nat.succ_pos _) hn hcount hm hb he) L hL h

end LogRank

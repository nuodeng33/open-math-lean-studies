module

public import LogRank.RefineAllSmall

/-! Stop at the first admissible cap and compare the two neighboring bases. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Refine.All

open Real
open scoped Classical
variable {n q r : ℕ}

def base (q n : ℕ) := max q (5000*n)
def cap (q n : ℕ) := ((base q n)^n)^(2878*n)

theorem first (hr : cap q 26 ≤ r) :
    ∃ n : ℕ, 26 ≤ n ∧ cap q n ≤ r ∧ r+1 ≤ cap q (n+1) := by
  have ex : ∃ t : ℕ, r+1 ≤ cap q (26+t) := by
    have h : r+1 ≤ base q (26+r) := le_trans (by omega) (le_max_right _ _)
    exact ⟨r,(h.trans (Nat.le_self_pow (by omega : 26+r ≠ 0) _)).trans
      (Nat.le_self_pow (by omega : 2878*(26+r) ≠ 0) _)⟩
  have hu := Nat.find_spec ex
  have hn : Nat.find ex ≠ 0 := by
    intro he
    rw [he,Nat.add_zero] at hu
    exact (Nat.not_succ_le_self _) (hu.trans hr)
  obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact ⟨26+t,Nat.le_add_right _ _,le_of_not_gt (Nat.find_min ex (m:=t) (by omega)),
    by rwa [ht] at hu⟩

theorem base_pos (hn : 1 ≤ n) (q : ℕ) : 0 < (base q n:ℝ) := by
  have hh : 0 < base q n := lt_of_lt_of_le (by omega) (le_max_right _ _)
  exact_mod_cast hh

theorem low (hq : 130000 ≤ q) (hl : log (q:ℝ) = 96*log 2) (h : r+1 ≤ cap q 26) :
    2+log ((r:ℝ)+1) ≤ boundary := by
  have he : base q 26 = q := max_eq_left (by omega)
  have hu : (r:ℝ)+1 ≤ ((base q 26:ℝ)^26)^(2878*26) := by
    unfold cap at h
    exact_mod_cast h
  have hh := log_le_log (by positivity) hu
  rw [log_pow,log_pow,he,hl] at hh
  push_cast at hh
  unfold boundary
  linarith only [hh]

theorem high (hn : 26 ≤ n) (h : cap q n ≤ r) :
    2878*(n:ℝ)^2*log (base q n:ℝ) ≤ 2+log ((r:ℝ)+1) := by
  have hb := base_pos (by omega : 1 ≤ n) q
  have hu : ((base q n:ℝ)^n)^(2878*n) ≤ (r:ℝ) := by
    unfold cap at h
    exact_mod_cast h
  have hl := log_le_log (by positivity) (hu.trans (le_add_of_nonneg_right zero_le_one))
  rw [log_pow,log_pow] at hl
  push_cast at hl
  linarith only [hl]

theorem jump (hn : 26 ≤ n) : base q (n+1) ≤ 2*base q n := by
  unfold base
  omega

end LogRank.Refine.All

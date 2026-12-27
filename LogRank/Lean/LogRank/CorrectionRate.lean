module

public import LogRank.CorrectedProtocol

/-! Fully specified integer choices for the fourth-root and the
square-root rates. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.CorrectionPower

open BinaryGrowth Weighted OrthogonalBound
variable {l b m d : ℕ}

def knob (m d l : ℕ) := max (Nat.sqrt (m/l)) (Nat.sqrt (Nat.sqrt (d/l))) + 1

theorem knob_pos (m d l : ℕ) : 0 < knob m d l := Nat.succ_pos _

theorem knob_price (hl : 0 < l) :
    m+1 ≤ knob m d l^2*l ∧ d+1 ≤ knob m d l^4*l := by
  have hx : Nat.sqrt (m/l)+1 ≤ knob m d l := Nat.succ_le_succ (le_max_left _ _)
  have hy : Nat.sqrt (Nat.sqrt (d/l))+1 ≤ knob m d l := Nat.succ_le_succ (le_max_right _ _)
  have he := (Nat.lt_succ_sqrt' _).trans_le (Nat.pow_le_pow_left hx 2)
  have hu := (Nat.lt_succ_sqrt' _).trans_le (Nat.pow_le_pow_left hy 2)
  have ht := (Nat.lt_succ_sqrt' (d/l)).trans_le (Nat.pow_le_pow_left hu 2)
  rw [← pow_mul] at ht
  exact ⟨(Nat.div_lt_iff_lt_mul hl).mp he,(Nat.div_lt_iff_lt_mul hl).mp ht⟩

theorem tuning (r j : ℕ) : r ≤ 4^(j+(level r-j))+1 :=
  (scale r).1.trans (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide)
    (show level r ≤ j+(level r-j) by omega)) _)

theorem height_dyadic {q : ℕ} (hq : 0 < q) : 2^height q ≤ 2*q := by
  rw [height,pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hq.ne')

def budget (r m d : ℕ) :=
  let L := height (1+r+m)
  let b := knob m d L
  let j := height (4*b*L)
  1600256*b*L*(level r-j+1)^2

theorem cost_budget (r m d : ℕ) :
    let L := height (1+r+m)
    let b := knob m d L
    let j := height (4*b*L)
    Correlation.bits j (level r-j) ≤ budget r m d := by
  let L := height (1+r+m)
  let b := knob m d L
  let j := height (4*b*L)
  have hL : 0 < L := height_pos _
  have hb : 0 < b := knob_pos _ _ _
  have hh : 2^j ≤ 2*(4*b*L) := height_dyadic (by positivity)
  change 200032*(level r-j+1)^2*2^j ≤ 1600256*b*L*(level r-j+1)^2
  exact (Nat.mul_le_mul_left _ hh).trans_eq (by ring)

end LogRank.CorrectionPower

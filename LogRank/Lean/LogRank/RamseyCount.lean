module

public import LogRank.PatternSubsets

/-! A factorial bound in the union estimate retains the
logarithmic correction in the size of the forbidden set. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FourTree

open Finset Grid Signal LogRank.Positive
variable {n t m q N k u p d a : ℕ}

set_option synthInstance.maxSize 2048

variable {l : ℕ}

theorem factorial_price (k : ℕ) : k^k ≤ 4^k*k.factorial := by
  induction k with
  | zero => decide
  | succ k ih =>
    by_cases hz : k = 0
    · subst k; decide
    have he : (k+1)^k ≤ 4*k^k := by
      have hp : 0 < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
      have hh := whole_power (Nat.pos_of_ne_zero hz)
      rw [show 1+(k:ℝ)⁻¹ = (k+1:ℝ)/k by field_simp,div_pow,div_le_iff₀ (by positivity)] at hh
      exact_mod_cast hh
    rw [pow_succ (k+1),pow_succ 4,Nat.factorial_succ]
    apply (Nat.mul_le_mul_right _ (he.trans (Nat.mul_le_mul_left _ ih))).trans
    exact le_of_eq (by ring)

theorem choose_price (N k : ℕ) : N.choose k * k^k ≤ 4^k * N^k := by
  apply (Nat.mul_le_mul_left (N.choose k) (factorial_price k)).trans
  apply le_trans _ (Nat.mul_le_mul_left (4^k) (Nat.descFactorial_le_pow N k))
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  exact le_of_eq (by ring)

theorem pair_exponent (hl : 0 < l) :
    (2*l).choose 2 + l = l*(2*l) := by
  rw [Nat.choose_two_right]
  have he : 2*l*(2*l-1) = 2*(l*(2*l)-l) := by
    rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_one]
    ring_nf
  rw [he,Nat.mul_div_cancel_left _ (by decide)]
  exact Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ (by omega))

theorem subset_price (hl : 0 < l) (hN : 16*N < 2^l*(2*l)) :
    2 * (N.choose (2*l):ℝ) * chance (2*l) < 1 := by
  let m := 2*l
  have hm : 0 < m := by unfold m; omega
  have hx : 2*2^l ≤ 2^m := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by unfold m; omega)
  have hh : 2*N.choose m*2^m < 2^(m.choose 2) := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ 2^l*m^m by omega)
    calc
      _ = (2*2^l) * 2^m * (N.choose m*m^m) := by ring
      _ ≤ 2^m * 2^m * (4^m * N^m) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ hx) (choose_price _ _)
      _ = (16*N)^m := by rw [← mul_assoc,← mul_pow,← mul_pow,← mul_pow]; rfl
      _ < (2^l*m)^m := Nat.pow_lt_pow_left hN hm.ne'
      _ = 2^(m.choose 2)*(2^l*m^m) := by
        rw [mul_pow,← pow_mul,← Nat.mul_assoc (2^(m.choose 2)),← pow_add]
        unfold m
        rw [pair_exponent hl]
  rw [chance,← mul_div_assoc,div_lt_one (by positivity)]
  exact_mod_cast hh

end LogRank.FourTree

module

public import LogRank.PeriodMoment

/-! Scalar moments of weighted independent signs, with the product of odd integers
kept as the pairing constant. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Halo

open Finset

variable {r : ℕ}

def bitSign (x : Fin r → Bool) (j : Fin r) : ℝ := if x j then -1 else 1

theorem bitSign_sq (x : Fin r → Bool) (j : Fin r) : bitSign x j ^ 2 = 1 := by
  unfold bitSign
  split <;> norm_num

private def twist (x : Fin r → Bool) : (Fin r → Bool) ≃ (Fin r → Bool) where
  toFun y j := Bool.xor (x j) (y j)
  invFun y j := Bool.xor (x j) (y j)
  left_inv y := by funext j; simp
  right_inv y := by funext j; simp

private theorem bit_twist (x y : Fin r → Bool) (j : Fin r) :
    bitSign (twist x y) j = bitSign x j * bitSign y j := by
  cases hx : x j <;> cases hy : y j <;> norm_num [bitSign, twist, hx, hy]

def pairSign (x : Fin r → Bool) (p : Fin r × Fin r) : ℝ :=
  bitSign x p.1 * bitSign x p.2

theorem pair_nonneg {D : Type} [Fintype D] (w : D → Fin r × Fin r) :
    0 ≤ ∑ x : Fin r → Bool, ∏ i, pairSign x (w i) := by
  let F (x : Fin r → Bool) := ∏ i, pairSign x (w i)
  change 0 ≤ ∑ x, F x
  by_cases h : ∀ x, 0 ≤ F x
  · exact sum_nonneg fun x _ => h x
  push Not at h
  obtain ⟨x, hx⟩ := h
  have he (y : Fin r → Bool) : F (twist x y) = F x * F y := by
    rw [show F x * F y = ∏ i, pairSign x (w i) * pairSign y (w i) from
      (prod_mul_distrib).symm]
    apply prod_congr rfl
    intro i _
    simp only [pairSign, bit_twist]
    ring
  have hz := Equiv.sum_comp (twist x) F
  simp only [he, ← mul_sum] at hz
  exact le_of_not_gt fun hn => (not_lt_of_ge (mul_pos_of_neg_of_neg hx hn).le)
    (hz.trans_lt hn)

def scalarSum (c : Fin r → ℝ) (x : Fin r → Bool) : ℝ :=
  ∑ j, bitSign x j * c j

private def turn (j : Fin r) := twist (fun i => decide (i = j))

private theorem turn_sign (x : Fin r → Bool) (j : Fin r) :
    bitSign (turn j x) j = -bitSign x j := by
  rw [turn, bit_twist]
  rw [show bitSign (fun i => decide (i = j)) j = -1 by simp [bitSign], neg_one_mul]

private theorem turn_diff (c : Fin r → ℝ) (x : Fin r → Bool) (j : Fin r) :
    scalarSum c x - scalarSum c (turn j x) = 2 * (bitSign x j * c j) := by
  rw [scalarSum, scalarSum, ← sum_sub_distrib, sum_eq_single j]
  · rw [turn_sign]
    ring
  · intro i _ hi
    rw [turn, bit_twist]
    simp [bitSign, hi]
  · simp

private theorem two_monomials (x y : ℝ) (d i : ℕ) (hi : i ≤ 2*d) :
    x^i * y^(2*d-i) + y^i * x^(2*d-i) ≤ x^(2*d) + y^(2*d) := by
  have he : 0 ≤ (|x|^i - |y|^i) * (|x|^(2*d-i) - |y|^(2*d-i)) := by
    rcases le_total |x| |y| with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (pow_le_pow_left₀ (abs_nonneg _) h _))
        (sub_nonpos.mpr (pow_le_pow_left₀ (abs_nonneg _) h _))
    exact mul_nonneg
      (sub_nonneg.mpr (pow_le_pow_left₀ (abs_nonneg _) h _))
      (sub_nonneg.mpr (pow_le_pow_left₀ (abs_nonneg _) h _))
  have hp (a : ℝ) : |a|^i * |a|^(2*d-i) = a^(2*d) := by
    rw [← pow_add, Nat.add_sub_of_le hi, pow_mul, sq_abs, ← pow_mul]
  have hx := le_abs_self (x^i * y^(2*d-i))
  have hy := le_abs_self (y^i * x^(2*d-i))
  rw [abs_mul, abs_pow, abs_pow] at hx hy
  linarith only [he, hp x, hp y, hx, hy]

private theorem odd_diff (x y b : ℝ) (hb : x - y = 2*b) (d : ℕ) :
    b * x^(2*d+1) + -b * y^(2*d+1) ≤
      (2*(d:ℝ)+1)*b^2 * (x^(2*d)+y^(2*d)) := by
  let s := ∑ i ∈ range (2*d+1), x^i * y^(2*d+1-1-i)
  have hs : 2*s ≤ (2*(d:ℝ)+1) * (x^(2*d)+y^(2*d)) := by
    have hh := sum_le_sum (s := range (2*d+1)) fun i hi =>
      two_monomials x y d i (Nat.le_of_lt_succ (mem_range.mp hi))
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_range] at hh
    have hf := geom_sum₂_comm x y (2*d+1)
    simp only [Nat.add_sub_cancel] at hf
    rw [← hf] at hh
    push_cast at hh
    simpa only [s, two_mul, Nat.add_sub_cancel] using hh
  have hn : s * (x-y) = x^(2*d+1) - y^(2*d+1) := geom_sum₂_mul _ _ _
  calc
    _ = b * (x^(2*d+1) - y^(2*d+1)) := by ring
    _ = b^2 * (2*s) := by rw [← hn, hb]; ring
    _ ≤ b^2 * ((2*(d:ℝ)+1) * (x^(2*d)+y^(2*d))) :=
      mul_le_mul_of_nonneg_left hs (sq_nonneg b)
    _ = _ := by ring

private theorem one_step (c : Fin r → ℝ) (j : Fin r) (d : ℕ) :
    (∑ x, bitSign x j * c j * scalarSum c x ^ (2*d+1)) ≤
      (2*(d:ℝ)+1) * c j ^ 2 * ∑ x, scalarSum c x ^ (2*d) := by
  let f (x : Fin r → Bool) := bitSign x j * c j * scalarSum c x ^ (2*d+1)
  let g (x : Fin r → Bool) := scalarSum c x ^ (2*d)
  have h (x : Fin r → Bool) :
      f x + f (turn j x) ≤ (2*(d:ℝ)+1) * c j ^ 2 * (g x + g (turn j x)) := by
    have hh := odd_diff _ _ _ (turn_diff c x j) d
    rw [mul_pow, bitSign_sq, one_mul] at hh
    simpa only [f, g, turn_sign, neg_mul] using hh
  have he := sum_le_sum (s := univ) (fun x _ => h x)
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib,
    Equiv.sum_comp (turn j) f, Equiv.sum_comp (turn j) g] at he
  change (∑ x, f x) ≤ (2*(d:ℝ)+1) * c j ^ 2 * ∑ x, g x
  linarith only [he]

def pairCost (d : ℕ) : ℝ := ∏ i ∈ range d, (2*(i:ℝ)+1)

theorem pairCost_le (d : ℕ) : pairCost d ≤ (d:ℝ)^d := by
  have hr := prod_range_reflect (fun i => 2*(i:ℝ)+1) d
  have he : pairCost d * pairCost d ≤ (d:ℝ)^d * (d:ℝ)^d := by
    unfold pairCost
    conv => lhs; rhs; rw [← hr]
    rw [← prod_mul_distrib, ← mul_pow,
      show ((d:ℝ)*d)^d = ∏ _ ∈ range d, ((d:ℝ)*d) by rw [prod_const, card_range]]
    apply prod_le_prod₀
    · intro i _
      positivity
    intro i hi
    have hh := mem_range.mp hi
    have ht : ((d-1-i:ℕ):ℝ) + i + 1 = d := by exact_mod_cast (show d-1-i+i+1=d by omega)
    nlinarith only [ht, sq_nonneg ((2*(i:ℝ)+1)-(d:ℝ)),
      congrArg (fun x : ℝ => x * (i:ℝ)) ht]
  nlinarith only [he, pow_nonneg (Nat.cast_nonneg (α := ℝ) d) d]

theorem scalar_moment (c : Fin r → ℝ) (d : ℕ) :
    (∑ x, scalarSum c x ^ (2*d)) ≤
      (Fintype.card (Fin r → Bool):ℝ) * pairCost d * (∑ j, c j ^ 2)^d := by
  induction d with
  | zero => simp [pairCost]
  | succ d ih =>
    have h := sum_le_sum (s := univ) fun j _ => one_step c j d
    rw [sum_comm] at h
    simp only [← sum_mul, ← mul_sum] at h
    have hstep : (∑ x, scalarSum c x ^ (2*(d+1))) ≤
        ((2*(d:ℝ)+1) * ∑ j, c j ^ 2) * ∑ x, scalarSum c x ^ (2*d) := by
      simpa only [scalarSum, show 2*(d+1) = 2*d+1+1 by omega, pow_succ' _ (2*d+1)]
        using h
    apply hstep.trans
    apply le_trans (mul_le_mul_of_nonneg_left ih (by positivity))
    rw [pairCost, pairCost, prod_range_succ, pow_succ]
    exact le_of_eq (by ring)

end LogRank.Halo

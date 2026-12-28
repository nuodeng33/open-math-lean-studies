module

public import LogRank.GradeResult
public import Mathlib.Topology.Order.IntermediateValue

/-! A negative real zero of the polynomial with squared binomial coefficients. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

open Finset

private def alt (a : ℕ → ℝ) (k n : ℕ) : ℝ :=
  ∑ j ∈ range n, (-1 : ℝ) ^ j * a (k + j)

private theorem alt_succ (a : ℕ → ℝ) (k n : ℕ) :
    alt a k (n + 1) = a k - alt a (k + 1) n := by
  unfold alt
  rw [sum_range_succ']
  simp only [pow_succ, mul_neg_one, neg_mul, sum_neg_distrib, Nat.add_assoc, Nat.add_comm 1,
    pow_zero, one_mul, Nat.add_zero]
  ring

private theorem alt_bounds {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j)
    (hb : ∀ j, 1 ≤ j → 2 * a (j + 1) ≤ a j) (n k : ℕ) (hk : 1 ≤ k) :
    0 ≤ alt a k n ∧ alt a k n ≤ a k := by
  induction n generalizing k with
  | zero => simp [alt, ha]
  | succ n ih =>
    rw [alt_succ]
    obtain ⟨hl, hu⟩ := ih (k + 1) (by omega)
    constructor <;> linarith only [hl, hu, hb k hk, ha (k + 1)]

private theorem choose_bound (s j : ℕ) (hj : 1 ≤ j) :
    2 * (s.choose (j + 1) : ℝ) ≤ (s.choose j : ℝ) * s := by
  have h : 2 * s.choose (j + 1) ≤ s.choose j * s := calc
    2 * s.choose (j + 1) = s.choose (j + 1) * 2 := Nat.mul_comm _ _
    _ ≤ s.choose (j + 1) * (j + 1) := Nat.mul_le_mul_left _ (by omega)
    _ = s.choose j * (s - j) := Nat.choose_succ_right_eq s j
    _ ≤ s.choose j * s := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  exact_mod_cast h

theorem root {s : ℕ} (hs : 2 ≤ s) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      (∑ j ∈ range (s + 1), (-t) ^ j * (s.choose j : ℝ) ^ 2) = 0 := by
  let P (x : ℝ) := ∑ j ∈ range (s + 1), (-x) ^ j * (s.choose j : ℝ) ^ 2
  let t : ℝ := 2 / (s : ℝ) ^ 2
  let a (j : ℕ) := t ^ j * (s.choose j : ℝ) ^ 2
  have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (0 : ℝ) < s := by linarith
  have ht : 0 < t := by unfold t; positivity
  have ht1 : t < 1 := by
    unfold t
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (s : ℝ) ^ 2)]
    nlinarith
  have ha : ∀ j, 0 ≤ a j := by
    intro j
    unfold a
    positivity
  have hb : ∀ j, 1 ≤ j → 2 * a (j + 1) ≤ a j := by
    intro j hj
    have hc := pow_le_pow_left₀ (by positivity) (choose_bound s j hj) 2
    have hd : 2 * t * (s.choose (j + 1) : ℝ) ^ 2 ≤ (s.choose j : ℝ) ^ 2 := by
      unfold t
      field_simp
      nlinarith only [hc]
    unfold a
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_left hd (pow_nonneg ht.le j)]
  have ha0 : a 0 = 1 := by simp [a]
  have ha1 : a 1 = 2 := by
    simp only [a, t, pow_one, Nat.choose_one_right]
    field_simp
  have hP0 : P 0 = 1 := by
    unfold P
    rw [sum_range_succ']
    simp [pow_succ]
  have hPt : P t ≤ 0 := by
    have he : P t = alt a 0 (s + 1) := by
      simp only [P, alt, a, zero_add, neg_eq_neg_one_mul t, mul_pow, mul_assoc]
    have he' := alt_succ a 1 (s - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ s)] at he'
    rw [he, alt_succ, he', ha0, ha1]
    linarith only [(alt_bounds ha hb (s - 1) (1 + 1) (by decide)).2, hb 1 le_rfl, ha1]
  have hcont : ContinuousOn P (Set.Icc 0 t) := by
    unfold P
    fun_prop
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' ht.le hcont
    (show (0 : ℝ) ∈ Set.Icc (P t) (P 0) from ⟨hPt, by linarith⟩)
  refine ⟨x, lt_of_le_of_ne hx.1 ?_, hx.2.trans_lt ht1, hx0⟩
  intro h
  rw [← h, hP0] at hx0
  norm_num at hx0

end LogRank.NilTest

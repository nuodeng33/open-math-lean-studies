module

public import LogRank.ShellPolynomialBase
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! A centered first difference controls both the large and the small arguments
of the monic Hamming sphere polynomials. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Shell

open Real
variable {n k j : ℕ} {X R : ℝ}

private def edge (n : ℕ) (X : ℝ) (j : ℕ) :=
  poly n X (j+1) - X / 2 * poly n X j

private theorem advance (n : ℕ) (X : ℝ) (j : ℕ) :
    poly n X (j+1) = X / 2 * poly n X j + edge n X j := by
  unfold edge
  ring

private theorem advance_edge (n : ℕ) (X : ℝ) (j : ℕ) :
    edge n X (j+1) = X / 2 * edge n X j +
      ((X / 2)^2 - (j+1:ℝ)*((n:ℝ)-j)) * poly n X j := by
  unfold edge
  rw [poly.eq_3]
  ring

private theorem coef (hn : 2*k ≤ n) (hj : j < 2*k) :
    0 ≤ (j+1:ℝ)*((n:ℝ)-j) ∧ (j+1:ℝ)*((n:ℝ)-j) ≤ 2*(k:ℝ)*n := by
  have h₁ : (j:ℝ)+1 ≤ 2*(k:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj
  have h₂ : 0 ≤ (n:ℝ) - j := sub_nonneg.mpr (Nat.cast_le.mpr (hj.le.trans hn))
  exact ⟨mul_nonneg (by positivity) h₂, mul_le_mul h₁
    (sub_le_self _ (Nat.cast_nonneg _)) h₂ (by positivity)⟩

private theorem large_step (hn : 2*k ≤ n) (hx : 0 ≤ X)
    (hb : 2*(k:ℝ)*n ≤ (X/2)^2) (hj : j ≤ 2*k) :
    (X/2)^j ≤ poly n X j ∧ 0 ≤ edge n X j := by
  induction j with
  | zero =>
    rw [pow_zero, edge, poly.eq_2, poly.eq_1]
    exact ⟨le_rfl, by linarith⟩
  | succ j ih =>
    obtain ⟨h₀,h₁⟩ := ih (Nat.le_of_succ_le hj)
    have hp := (pow_nonneg (show 0 ≤ X/2 by positivity) j).trans h₀
    constructor
    · rw [advance, pow_succ']
      exact (mul_le_mul_of_nonneg_left h₀ (by positivity)).trans (le_add_of_nonneg_right h₁)
    rw [advance_edge]
    exact add_nonneg (mul_nonneg (by positivity) h₁)
      (mul_nonneg (sub_nonneg.mpr ((coef hn (Nat.lt_of_succ_le hj)).2.trans hb)) hp)

private theorem small_step (hn : 2*k ≤ n) (hr : 0 ≤ R)
    (he : R^2 = 2*(k:ℝ)*n) (hx : |X/2| ≤ R) (hj : j ≤ 2*k) :
    |poly n X j| ≤ (2*R)^j ∧ |edge n X j| ≤ R*(2*R)^j := by
  induction j with
  | zero =>
    rw [pow_zero, edge, poly.eq_2, poly.eq_1, abs_one, mul_one, mul_one,
      show X - X/2 = X/2 by ring]
    exact ⟨le_rfl, hx⟩
  | succ j ih =>
    obtain ⟨h₀,h₁⟩ := ih (Nat.le_of_succ_le hj)
    obtain ⟨hc,hc'⟩ := coef hn (Nat.lt_of_succ_le hj)
    have hq : (X/2)^2 ≤ R^2 := by
      rw [← sq_abs (X/2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hx _
    have hd : |(X/2)^2 - (j+1:ℝ)*((n:ℝ)-j)| ≤ R^2 := by
      rw [abs_le]
      constructor <;> linarith only [hq, hc, hc', he, sq_nonneg (X/2)]
    constructor
    · rw [advance]
      apply (abs_add_le _ _).trans
      rw [abs_mul]
      apply (add_le_add (mul_le_mul hx h₀ (abs_nonneg _) hr) h₁).trans
      exact le_of_eq (by rw [pow_succ]; ring)
    rw [advance_edge]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    apply (add_le_add (mul_le_mul hx h₁ (abs_nonneg _) hr)
      (mul_le_mul hd h₀ (abs_nonneg _) (sq_nonneg _))).trans
    exact le_of_eq (by rw [pow_succ]; ring)

theorem poly_neg (n : ℕ) (X : ℝ) (j : ℕ) :
    poly n (-X) j = (-1:ℝ)^j * poly n X j := by
  induction j using Nat.twoStepInduction with
  | zero => simp [poly]
  | one => simp [poly]
  | more j h₀ h₁ =>
    rw [poly.eq_3, poly.eq_3 n X j, h₀, h₁, pow_succ _ (j+1), pow_succ _ j]
    ring

theorem poly_abs (n k : ℕ) (X : ℝ) : poly n |X| (2*k) = poly n X (2*k) := by
  rcases le_total 0 X with hx | hx
  · rw [abs_of_nonneg hx]
  rw [abs_of_nonpos hx, poly_neg, pow_mul]
  norm_num

theorem poly_bound_strong (hk : 0 < k) (hn : 2*k ≤ n) (X : ℝ) :
    X^(2*k) ≤ (4:ℝ)^k * poly n X (2*k) + (40*(k:ℝ)*n)^k := by
  rcases le_total (2*(k:ℝ)*n) ((X/2)^2) with hx | hx
  · have hb : 2*(k:ℝ)*n ≤ (|X|/2)^2 := by
      rw [div_pow, sq_abs, ← div_pow]
      exact hx
    have hh := (large_step hn (abs_nonneg X) hb le_rfl).1
    rw [poly_abs] at hh
    apply le_add_of_le_of_nonneg _ (by positivity)
    apply le_trans _ (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (4:ℝ)^k))
    exact le_of_eq (by rw [pow_mul, pow_mul, ← mul_pow, div_pow, sq_abs]; ring_nf)
  let R := √(2*(k:ℝ)*n)
  have hr : 0 ≤ R := sqrt_nonneg _
  have he : R^2 = 2*(k:ℝ)*n := sq_sqrt (by positivity)
  have hb : |X/2| ≤ R := le_of_sq_le_sq (by rw [sq_abs, he]; exact hx) hr
  have hh := (small_step hn hr he hb le_rfl).1
  have hu : X^(2*k) ≤ (8*(k:ℝ)*n)^k := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) (by linarith only [hx]) _
  have hv : -((4:ℝ)^k * poly n X (2*k)) ≤ (32*(k:ℝ)*n)^k := by
    rw [← mul_neg]
    apply (mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hh)
      (by positivity : 0 ≤ (4:ℝ)^k)).trans
    rw [pow_mul, ← mul_pow, mul_pow _ _ 2, he]
    exact le_of_eq (by ring_nf)
  have hsum := pow_add_pow_le (by positivity : 0 ≤ 8*(k:ℝ)*n)
    (by positivity : 0 ≤ 32*(k:ℝ)*n) hk.ne'
  rw [show 8*(k:ℝ)*n + 32*k*n = 40*(k:ℝ)*n by ring] at hsum
  linarith only [hu, hv, hsum]

theorem poly_bound {n k : ℕ} (hk : 0 < k) (hn : 2*k ≤ n) (X : ℝ) :
    X^(2*k) ≤ (4:ℝ)^k * poly n X (2*k) + (128*(k:ℝ)*n)^k := by
  apply (poly_bound_strong hk hn X).trans
  gcongr
  norm_num

end LogRank.Shell

import ParityProbe
import Mathlib.Algebra.BigOperators.Intervals

/-! The exact positive top-row sum and the necessary denominator test for
a probe-tied ray, obtained by reversing the index twice. -/
namespace MAIS.CoinLine.Parity
open Finset

def rect (a b p c : ℕ) := p*b - (414*b + c*a)
def topSum (a b : ℕ) := ∑ p ∈ range 827, rect a b p 827

private theorem triangular (b n h : ℕ) (lo : n*b < h) (hi : h ≤ (n+1)*b)
    (hn : n ≤ 827) :
    2 * ∑ j ∈ range 827, (h - (j+1)*b) = n * (2*h - (n+1)*b) := by
  let f := fun j : ℕ => h - (j+1)*b
  have short : ∑ j ∈ range n, f j = ∑ j ∈ range 827, f j := by
    refine sum_subset (range_mono hn) ?_
    intro i _ hno
    have hni : n ≤ i := Nat.le_of_not_gt (mt mem_range.mpr hno)
    exact Nat.sub_eq_zero_of_le (hi.trans (Nat.mul_le_mul_right b (Nat.succ_le_succ hni)))
  change 2 * ∑ j ∈ range 827, f j = _
  rw [← short, two_mul]
  conv => lhs; rhs; rw [← sum_range_reflect f n]
  rw [← sum_add_distrib]
  have eq : ∀ i ∈ range n, f i + f (n - 1 - i) = 2*h - (n+1)*b := by
    intro i hi
    have hi' := mem_range.mp hi
    have hi1 := Nat.mul_le_mul_right b (show i+1 ≤ n by omega)
    have hi2 := Nat.mul_le_mul_right b (show n-1-i+1 ≤ n by omega)
    have he : (i+1)*b + (n-1-i+1)*b = (n+1)*b := by
      rw [← Nat.add_mul,show i+1+(n-1-i+1) = n+1 by omega]
    unfold f
    omega
  exact (sum_congr rfl eq).trans (by rw [sum_const,card_range,smul_eq_mul])

theorem top_no_div {a b : ℕ} (ha : 0 < a) (hb0 : 0 < b) (hb : b ≤ 827)
    (hp : b < 413*b - 827*a) : ¬ 308947 ∣ topSum a b := by
  let h := 413*b - 827*a
  let n := (h-1)/b
  have hlow : n*b < h := by
    have hg : n*b ≤ h-1 := Nat.div_mul_le_self _ _
    change b < h at hp
    omega
  have hhigh : h ≤ (n+1)*b := by
    have hg : h-1 < (n+1)*b := (Nat.div_lt_iff_lt_mul hb0).mp (Nat.lt_succ_self n)
    omega
  have hn : 0 < n := Nat.div_pos (show b ≤ h-1 by unfold h; omega) hb0
  have hnb : n ≤ 827 := by
    by_contra! hg
    have h' := Nat.mul_le_mul_right b (show 413 ≤ n by omega)
    unfold h at hlow
    omega
  have sum : topSum a b = ∑ j ∈ range 827, (h - (j+1)*b) := by
    unfold topSum
    rw [← sum_range_reflect]
    refine sum_congr rfl ?_
    intro i hi
    have hi' := mem_range.mp hi
    have e : (827-1-i)*b + (i+1)*b = 827*b := by
      rw [← Nat.add_mul,show 827-1-i+(i+1) = 827 by omega]
    unfold rect h
    omega
  intro hdiv
  apply no_probe_tie_divisibility n a b hn ha hb hlow hhigh
  change 308947 ∣ n * (2*h - (n+1)*b)
  rw [← triangular b n h hlow hhigh hnb, ← sum]
  exact dvd_mul_of_dvd_right hdiv 2

end MAIS.CoinLine.Parity

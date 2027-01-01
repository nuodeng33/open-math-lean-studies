import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! Arithmetic of the integral six-line cut lattice.
Both orientations of every edge are counted. -/
namespace SixCut
abbrev Slot := Fin 6

def bit (s : Finset Slot) (i : Slot) : ℤ := if i ∈ s then 1 else 0

def cut (s : Finset Slot) (i j : Slot) : ℤ :=
  bit s i * (1-bit s j) + (1-bit s i) * bit s j

theorem bit_sum (s : Finset Slot) :
    ∑ i, bit s i = (s.card : ℤ) := by
  simp [bit]

theorem cut_sum (s : Finset Slot) :
    ∑ i, ∑ j, cut s i j = 2 * (s.card : ℤ) * (6-s.card) := by
  simp only [cut,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,
    bit_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat,mul_one]
  rw [← Finset.sum_mul,← Finset.sum_mul,
    Finset.sum_sub_distrib,bit_sum]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat,mul_one]
  ring

theorem cut_bit (s : Finset Slot) (i j : Slot) :
    cut s i j = 0 ∨ cut s i j = 1 := by
  unfold cut bit
  split <;> split <;> decide

theorem square_bounds {b o : ℤ} (ho : o = 0 ∨ o = 1)
    (hb : ∃ k : ℤ, b = 2*k+o) :
    o ≤ b^2 ∧ 2*b-b^2 ≤ o := by
  obtain ⟨k,rfl⟩ := hb
  rcases ho with rfl | rfl
  · constructor
    · exact sq_nonneg _
    · rcases le_or_gt k 0 with hk | hk
      · nlinarith [sq_nonneg k]
      · have hk' : 1 ≤ k := by omega
        nlinarith [mul_nonneg (show 0 ≤ k by omega) (sub_nonneg.mpr hk')]
  · constructor
    · rcases le_or_gt 0 k with hk | hk
      · nlinarith [sq_nonneg k]
      · have hk' : k ≤ -1 := by omega
        nlinarith [mul_nonneg (show 0 ≤ -k by omega) (show 0 ≤ -k-1 by omega)]
    · nlinarith [sq_nonneg k]

theorem totals (s : Finset Slot) (b : Slot → Slot → ℤ)
    (hb : ∀ i j, ∃ t : ℤ, b i j = 2*t + cut s i j) :
    2 * (s.card : ℤ) * (6-s.card) ≤ ∑ i, ∑ j, b i j ^ 2 ∧
    2 * (∑ i, ∑ j, b i j) - (∑ i, ∑ j, b i j ^ 2) ≤
      2 * (s.card : ℤ) * (6-s.card) := by
  rw [← cut_sum]
  constructor
  · exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      (square_bounds (cut_bit s i j) (hb i j)).1
  · have h0 : ∑ i, ∑ j, (2*b i j - b i j^2) ≤ ∑ i, ∑ j, cut s i j :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      (square_bounds (cut_bit s i j) (hb i j)).2
    simpa only [Finset.sum_sub_distrib,← Finset.mul_sum] using h0

end SixCut
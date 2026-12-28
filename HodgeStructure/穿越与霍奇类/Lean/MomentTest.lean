import SignEnergy
import Mathlib.Tactic.IntervalCases

/-! Two endpoint tests used in the degree descent.
The integral geometry giving these moments and these second derivatives
is outside this file. -/
noncomputable section
open Finset
open scoped Classical
namespace CenterCheck

def Q (x : ℝ) : ℝ := 348975+35299*x^2-275*x^4+x^6

theorem majorant (k : ℤ) (h : |2*k+1| ≤ 21) :
    215040 * |((2*k+1:ℤ) : ℝ)| ≤ Q ((2*k+1:ℤ) : ℝ) := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  have hk : -11 ≤ k := by omega
  have hk' : k ≤ 10 := by omega
  interval_cases k <;> norm_num [Q]

theorem six_moments {ι : Type} [Fintype ι] (p : ι → ℝ) (h : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (x : ι → ℝ)
    (hx : ∀ i, ∃ k : ℤ, |2*k+1| ≤ 21 ∧ x i = ((2*k+1:ℤ):ℝ))
    (h₂ : ∑ i, p i * x i ^ 2 = 21)
    (h₄ : ∑ i, p i * x i ^ 4 = 1281)
    (h₆ : ∑ i, p i * x i ^ 6 = 126021) :
    (∑ i, p i * x i) ≤ 225 / 56 := by
  have he (i : ι) : 215040 * (p i * x i) ≤ 348975 * p i +
      35299 * (p i * x i ^ 2) - 275 * (p i * x i ^ 4) + p i * x i ^ 6 := by
    obtain ⟨k,hk,hz⟩ := hx i
    have hb : 215040 * x i ≤ Q (x i) := by
      rw [hz]
      exact le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)) (majorant k hk)
    unfold Q at hb
    linarith only [mul_le_mul_of_nonneg_left hb (h i)]
  have hu := sum_le_sum (s := univ) fun i _ => he i
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,hs,h₂,h₄,h₆] at hu
  linarith

theorem excludes_five {ι : Type} [Fintype ι] (p : ι → ℝ) (h : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (x : ι → ℝ)
    (hx : ∀ i, ∃ k : ℤ, |2*k+1| ≤ 21 ∧ x i = ((2*k+1:ℤ):ℝ))
    (h₁ : 21 / 5 ≤ ∑ i, p i * x i)
    (h₂ : ∑ i, p i * x i ^ 2 = 21)
    (h₄ : ∑ i, p i * x i ^ 4 = 1281)
    (h₆ : ∑ i, p i * x i ^ 6 = 126021) : False := by
  linarith only [h₁,six_moments p h hs x hx h₂ h₄ h₆]

theorem balance {ι : Type} (A B : Finset ι) (M : ι → ι → ℝ) {a : ℝ} (ha : 0 < a)
    (hs : ∀ i j, M i j = M j i)
    (hA : ∀ i ∈ A, ∑ j ∈ B, M i j = a)
    (hB : ∀ j ∈ B, ∑ i ∈ A, M j i = a) :
    A.card = B.card := by
  have e : (A.card : ℝ) * a = (B.card : ℝ) * a := by
    calc
      _ = ∑ i ∈ A, ∑ j ∈ B, M i j := by
        rw [← nsmul_eq_mul, ← sum_const]
        exact sum_congr rfl fun i hi => (hA i hi).symm
      _ = ∑ j ∈ B, ∑ i ∈ A, M j i := by
        rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => hs i j
      _ = _ := by
        rw [← nsmul_eq_mul, ← sum_const]
        exact sum_congr rfl fun j hj => hB j hj
  exact_mod_cast (mul_right_cancel₀ ha.ne' e)

end CenterCheck

import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace CubeRelations

variable {W Γ I : Type*} [AddCommGroup W] [Group Γ]

structure Signs (W Γ : Type*) [AddCommGroup W] [Group Γ] where
  χ : W → Γ → ℤ
  twice : ∀ a : W, a + a = 0
  unit : ∀ g, χ 0 g = 1
  one : ∀ a, χ a 1 = 1
  combine : ∀ a b g, χ (a+b) g = χ a g * χ b g
  multiply : ∀ a g h, χ a (g*h) = χ a g * χ a h
  detects : ∀ a : W, a ≠ 0 → ∃ g, χ a g = -1

def point [DecidableEq W] (x a : W) : ℤ := if x = a then 1 else 0

def four [DecidableEq W] (x a b : W) : ℤ :=
  point x 0 + point x a + point x b + point x (a+b)

namespace Signs
variable (S : Signs W Γ)

def cell (a b : W) (g : Γ) : ℤ :=
  if S.χ a g = 1 ∧ S.χ b g = 1 then 1 else 0

theorem dichotomy (a : W) (g : Γ) : S.χ a g = 1 ∨ S.χ a g = -1 := by
  have k := S.combine a a g
  rw [S.twice, S.unit] at k
  have h : (S.χ a g - 1) * (S.χ a g + 1) = 0 := by
    calc
      _ = S.χ a g * S.χ a g - 1 := by ring
      _ = 0 := by rw [← k, sub_self]
  rcases Int.mul_eq_zero.mp h with a | b
  · left; omega
  · right; omega

theorem expand (a b : W) (g : Γ) :
    4 * S.cell a b g = S.χ 0 g + S.χ a g + S.χ b g + S.χ (a+b) g := by
  rw [cell, S.unit, S.combine]
  rcases S.dichotomy a g with ha | ha <;>
    rcases S.dichotomy b g with hb | hb <;> rw [ha, hb] <;> decide

variable [Fintype Γ] [DecidableEq W]

omit [DecidableEq W] in
theorem vanishes (a : W) (ha : a ≠ 0) : ∑ g, S.χ a g = 0 := by
  obtain ⟨t,ht⟩ := S.detects a ha
  have h := Equiv.sum_comp (Equiv.mulLeft t) (S.χ a)
  change ∑ g, S.χ a (t*g) = ∑ g, S.χ a g at h
  simp only [S.multiply, ht, neg_one_mul, Finset.sum_neg_distrib] at h
  omega

theorem orthogonal (x a : W) :
    ∑ g, S.χ x g * S.χ a g = Fintype.card Γ * point x a := by
  by_cases h : x = a
  · subst x
    simp only [← S.combine, S.twice, S.unit, point, ite_true, mul_one, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
  · have hne : x+a ≠ 0 := by
      intro hzero
      apply h
      apply add_right_cancel (b := a)
      rw [hzero, S.twice]
    simp only [← S.combine, S.vanishes (x+a) hne, point, ite_eq_right h, mul_zero]

theorem spectrum (x a b : W) :
    ∑ g, S.χ x g * (4 * S.cell a b g) = Fintype.card Γ * four x a b := by
  simp only [S.expand, mul_add, Finset.sum_add_distrib, S.orthogonal, four]

variable [Fintype I]

omit [Fintype Γ] [DecidableEq W] in
theorem mass (a b : I → W) (z : I → ℤ)
    (h : ∀ g, ∑ i, z i * S.cell (a i) (b i) g = 0) :
    ∑ i, z i = 0 := by
  simpa only [cell, S.one, and_self, ite_true, mul_one] using h 1

theorem coefficients (a b : I → W) (z : I → ℤ)
    (h : ∀ g, ∑ i, z i * S.cell (a i) (b i) g = 0) (x : W) :
    ∑ i, z i * four x (a i) (b i) = 0 := by
  have hc : (Fintype.card Γ : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr Fintype.card_ne_zero
  refine ((Int.mul_eq_zero (a := (Fintype.card Γ : ℤ))).mp ?_).resolve_left hc
  calc
    _ = ∑ i, z i * (∑ g, S.χ x g * (4 * S.cell (a i) (b i) g)) := by
      simp only [S.spectrum, Finset.mul_sum, mul_left_comm (z _) (Fintype.card Γ : ℤ)]
    _ = ∑ g, ∑ i, z i * (S.χ x g * (4 * S.cell (a i) (b i) g)) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = ∑ g, S.χ x g * (4 * ∑ i, z i * S.cell (a i) (b i) g) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g _
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = 0 := by simp only [h, mul_zero, Finset.sum_const_zero]

end Signs

end CubeRelations

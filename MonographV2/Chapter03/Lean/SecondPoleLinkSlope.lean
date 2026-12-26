import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Consequences of the mixed row at a constant pole, before any choice of
residue coordinates. Each strict inequality yields a zero residue. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
noncomputable section
set_option maxHeartbeats 1200000

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

theorem pole_high (x H h₀ h₁ : K) (M : Γ) (hM : 0 < M)
    (h6 : v 6 = 1) (hx : 1 < v x) (he : v (x*H) < M) (h0 : v h₀ ≤ M)
    (h : H*x^2=6*h₀+6*x*h₁) : v H < M ∧ v h₁ < M := by
  have hx' := zero_lt_one.trans hx
  have hh : v H < M := by
    rw [map_mul] at he
    exact lt_of_le_of_lt (le_mul_of_one_le_left zero_le hx.le) he
  have hA : v ((x*H)*x) < M*v x := by
    rw [map_mul]
    exact mul_lt_mul_of_pos_right he hx'
  have hB : v (6*h₀) < M*v x := by
    rw [map_mul,h6,one_mul]
    exact h0.trans_lt (lt_mul_of_one_lt_right hM hx)
  have hs := v.map_sub_lt hA hB
  have eq : (x*H)*x-6*h₀=h₁*x*6 := by linear_combination h
  rw [eq,map_mul,h6,mul_one,map_mul] at hs
  exact ⟨hh,(mul_lt_mul_iff_left₀ hx').mp hs⟩

theorem pole_middle (x H h₀ h₁ J a b f g : K) (A B : Γ)
    (hA : 0 < A) (hB : 0 < B) (h4 : v 4 = 1) (h6 : v 6 = 1)
    (h8 : v 8 = 1) (h24 : v 24 = 1)
    (hx : v x ≤ 1) (he : v (x*H) < A*B) (hj : v J < A*B)
    (ha : v a ≤ A) (hb : v b ≤ B) (hf : v f < A) (hg : v g < B)
    (h : H*x^2=6*h₀+6*x*h₁) (hJ : J=8*h₁+24*(a*g+b*f)-4*(x*H)) :
    v h₀ < A*B ∧ v h₁ < A*B := by
  have hag : v (a*g) < A*B := by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_right ha zero_le).trans_lt (mul_lt_mul_of_pos_left hg hA)
  have hbf : v (b*f) < A*B := by
    rw [map_mul,mul_comm (v b)]
    exact (mul_le_mul_of_nonneg_left hb zero_le).trans_lt (mul_lt_mul_of_pos_right hf hB)
  have h24' : v (24*(a*g+b*f)) < A*B := by
    rw [map_mul,h24,one_mul]
    exact v.map_add_lt hag hbf
  have h4' : v (4*(x*H)) < A*B := by rw [map_mul,h4,one_mul];exact he
  have h1 := v.map_sub_lt (v.map_add_lt hj h4') h24'
  have heq : J+4*(x*H)-24*(a*g+b*f)=8*h₁ := by linear_combination hJ
  rw [heq,map_mul,h8,one_mul] at h1
  have hA' : v ((x*H)*x) < A*B := by
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le hx).trans_lt he
  have hB' : v (6*(h₁*x)) < A*B := by
    rw [map_mul,h6,one_mul,map_mul]
    exact (mul_le_of_le_one_right zero_le hx).trans_lt h1
  have h0 := v.map_sub_lt hA' hB'
  have eq : (x*H)*x-6*(h₁*x)=6*h₀ := by linear_combination h
  rw [eq,map_mul,h6,one_mul] at h0
  exact ⟨h0,h1⟩

#print axioms pole_high
#print axioms pole_middle
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

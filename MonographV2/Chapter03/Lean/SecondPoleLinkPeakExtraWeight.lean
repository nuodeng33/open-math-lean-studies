import Mathlib.RingTheory.Valuation.ValuationSubring

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
noncomputable section
set_option maxHeartbeats 1600000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (μ : K)

def SmallAt (x : K) : Prop := v μ*v x<1

namespace SmallAt
variable {v μ} {x y : K}

theorem add (a : SmallAt v μ x) (b : SmallAt v μ y) : SmallAt v μ (x+y) := by
  unfold SmallAt at *
  rw [←map_mul,mul_add]
  exact v.map_add_lt (by rwa [map_mul]) (by rwa [map_mul])

theorem sub (a : SmallAt v μ x) (b : SmallAt v μ y) : SmallAt v μ (x-y) := by
  unfold SmallAt at *
  rw [←map_mul,mul_sub]
  exact v.map_sub_lt (by rwa [map_mul]) (by rwa [map_mul])

theorem left (a : SmallAt v μ x) (b : v y≤1) : SmallAt v μ (y*x) := by
  unfold SmallAt at *
  rw [map_mul,mul_left_comm]
  exact (mul_le_of_le_one_left zero_le b).trans_lt a

theorem right (a : SmallAt v μ x) (b : v y≤1) : SmallAt v μ (x*y) := by
  rw [mul_comm x y]
  exact a.left b

theorem bounded (a : v μ<1) (b : v x≤1) : SmallAt v μ x :=
  (mul_le_of_le_one_right zero_le b).trans_lt a

theorem first (a : v μ<1) (b : v μ*v x^2<1) : SmallAt v μ x := by
  rcases le_or_gt (v x) 1 with u|u
  · exact bounded a u
  exact (mul_le_mul_of_nonneg_left (le_self_pow₀ u.le (show (2:ℕ)≠0 by decide)) zero_le).trans_lt b

end SmallAt

#print axioms SmallAt
#print axioms SmallAt.add
#print axioms SmallAt.sub
#print axioms SmallAt.left
#print axioms SmallAt.right
#print axioms SmallAt.bounded
#print axioms SmallAt.first
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

import SecondPoleLinkPeakExtraMeasure

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Upper
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
variable {v : Valuation K Γ} {μ : K} {A B : Γ} {x : Raw K}

theorem Bounds.posM (h : Bounds v μ A B x) : 0<A*B := mul_pos h.posA h.posB

theorem Bounds.paired (h : Bounds v μ A B x) :
    Fits v μ 0 (A*B) x.z ∧ Fits v μ 0 (A*B) (x.a*x.b) ∧
    Fits v μ 1 (A*B) (x.b*x.f) ∧ Fits v μ 1 (A*B) (x.a*x.g) ∧
    Fits v μ 2 (A*B) (x.f*x.g) ∧ Fits v μ 1 (A*B) x.e ∧
    Fits v μ 1 (A*B) (x.a^3) ∧ Fits v μ 2 (A*B) (x.a^2*x.f) ∧
    Fits v μ 1 (A*B) x.a ∧ Fits v μ 2 (A*B) x.f ∧
    Decays v μ 1 (A*B) (x.b*x.z) ∧ Decays v μ 2 (A*B) (x.g*x.z) := by
  have u : v (μ*x.a^2)≤B := by
    rw [map_mul,map_pow]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le h.a _) zero_le).trans h.cubic
  have strictB (b : K) (hb : v b≤B) : v (μ*x.z*b)<A*B := by
    rw [map_mul,map_mul]
    exact (mul_le_mul_of_nonneg_left hb zero_le).trans_lt (mul_lt_mul_of_pos_right h.strict h.posB)
  unfold Fits Decays
  simp only [pow_zero,pow_one,one_mul]
  refine ⟨h.pair,?_,?_,?_,?_,h.e,?_,?_,?_,?_,?_,?_⟩
  · rw [map_mul]
    exact mul_le_mul h.a h.b zero_le zero_le
  · rw [mul_comm x.b,←mul_assoc,map_mul]
    exact mul_le_mul h.f h.b zero_le zero_le
  · rw [mul_left_comm,map_mul]
    exact mul_le_mul h.a h.g zero_le zero_le
  · rw [sq,mul_mul_mul_comm,map_mul]
    exact mul_le_mul h.f h.g zero_le zero_le
  · rw [show μ*x.a^3=x.a*(μ*x.a^2) by ring,map_mul]
    exact mul_le_mul h.a u zero_le zero_le
  · rw [show μ^2*(x.a^2*x.f)=μ*x.f*(μ*x.a^2) by ring,map_mul]
    exact mul_le_mul h.f u zero_le zero_le
  · rw [mul_comm,map_mul]
    exact mul_le_mul h.a h.weak zero_le zero_le
  · rw [show μ^2*x.f=μ*x.f*μ by ring,map_mul]
    exact mul_le_mul h.f h.weak zero_le zero_le
  · rw [mul_comm x.b,←mul_assoc]
    exact strictB x.b h.b
  rw [show μ^2*(x.g*x.z)=μ*x.z*(μ*x.g) by ring]
  exact strictB _ h.g

#print axioms Bounds.posM
#print axioms Bounds.paired
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Upper

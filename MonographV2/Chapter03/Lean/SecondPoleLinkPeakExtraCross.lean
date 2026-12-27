import SecondPoleLinkPeakExtraMeasure

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Upper
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
variable {v : Valuation K Γ} {μ : K} {A B : Γ} {x : Raw K}

theorem Bounds.cross {t : K} (h : Bounds v μ A B x) (v₀ : v t=A) :
    Fits v μ 1 B (t*x.a) ∧ Decays v μ 1 B (t*x.z) ∧ Decays v μ 1 B (t*x.b) ∧
    Decays v μ 1 B (t*(x.a*x.b)) ∧ Decays v μ 2 B (t*x.g) ∧
    Decays v μ 2 B (t*(x.a*x.g)) ∧ Decays v μ 2 B (t*(x.b*x.f)) ∧
    Decays v μ 2 B (t*x.e) := by
  have e₁ : v μ*A*B<B := mul_lt_of_lt_one_left h.posB h.narrowA
  have e₂ : v μ*A*(A*B)<B := by
    rw [←mul_assoc, mul_assoc (v μ),←sq]
    exact mul_lt_of_lt_one_left h.posB h.narrow
  have e₃ (u : K) (w : v u≤A*B) : v (μ*(t*u))<B := by
    rw [←mul_assoc,map_mul,map_mul,v₀]
    exact (mul_le_mul_of_nonneg_left w zero_le).trans_lt e₂
  have e₄ (u : K) (w : v (μ*u)≤A*B) : v (μ^2*(t*u))<B := by
    rw [show μ^2*(t*u)=μ*(t*(μ*u)) by ring]
    exact e₃ _ w
  unfold Fits Decays
  simp only [pow_one]
  refine ⟨?_,e₃ _ h.pair,?_,e₃ _ ?_,?_,e₄ _ ?_,e₄ _ ?_,e₄ _ h.e⟩
  · rw [←mul_assoc,map_mul,map_mul,v₀]
    refine (mul_le_mul_of_nonneg_left h.a zero_le).trans ?_
    rw [mul_assoc,←sq]
    exact h.cubic
  · rw [←mul_assoc,map_mul,map_mul,v₀]
    exact (mul_le_mul_of_nonneg_left h.b zero_le).trans_lt e₁
  · rw [map_mul]
    exact mul_le_mul h.a h.b zero_le zero_le
  · rw [sq,mul_mul_mul_comm,map_mul,map_mul v μ t,v₀]
    exact (mul_le_mul_of_nonneg_left h.g zero_le).trans_lt e₁
  · rw [mul_left_comm,map_mul]
    exact mul_le_mul h.a h.g zero_le zero_le
  rw [mul_comm x.b,←mul_assoc,map_mul]
  exact mul_le_mul h.f h.b zero_le zero_le

#print axioms Bounds.cross
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Upper

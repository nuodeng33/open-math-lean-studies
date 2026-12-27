import SecondPoleLinkMiddleRange

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
noncomputable section
set_option maxHeartbeats 1500000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

/-- The same scalar works in all three entries, including those whose
coefficient of u has zero residue. The hypotheses are strict inequalities
on the two original linear combinations. -/
theorem deep_ratio (u w l f p k : K) (M : Γ)
    (hl : 0<v l) (hm : 0<M)
    (hp : v p≤M) (hk : v k=M)
    (h : v (p+u*f)<M) (he : v (w*f+l*k)<v l*M) :
    w≠0 ∧ v (u*l/w)≤1 := by
  have hu := v.map_sub_le h.le hp
  rw [add_sub_cancel_left] at hu
  have h₀ : v (-(l*k))=v l*M := by rw [v.map_neg,map_mul,hk]
  have h₁ := v.map_add_eq_of_lt_left (he.trans_eq h₀.symm)
  rw [show -(l*k)+(w*f+l*k)=w*f by ring,h₀,map_mul] at h₁
  have hw : 0<v w := pos_of_mul_pos_left ((mul_pos hl hm).trans_eq h₁.symm) zero_le
  refine ⟨(_root_.map_ne_zero v).mp hw.ne',?_⟩
  rw [map_div₀,div_le_one₀ hw,map_mul]
  apply (mul_le_mul_iff_left₀ (pos_of_mul_pos_right ((mul_pos hl hm).trans_eq h₁.symm) zero_le)).mp
  rw [h₁,mul_right_comm,←map_mul,mul_comm (v l)]
  exact mul_le_mul_of_nonneg_right hu zero_le

theorem deep_proportional (u w l f p k : K) (M : Γ)
    (hl : 0<v l) (hw : w≠0) (hr : v (u*l/w)≤1)
    (h : v (p+u*f)<M) (he : v (w*f+l*k)<v l*M) :
    v (p-u*l/w*k)<M := by
  have hl' := (_root_.map_ne_zero v).mp hl.ne'
  have h₁ : v ((w*f+l*k)/l)<M := by
    rw [map_div₀,div_lt_iff₀ hl,mul_comm M]
    exact he
  have h₂ : v ((u*l/w)*((w*f+l*k)/l))<M := by
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le hr).trans_lt h₁
  have h₃ := v.map_sub_lt h h₂
  rw [show p+u*f-u*l/w*((w*f+l*k)/l)=p-u*l/w*k by field_simp;ring] at h₃
  exact h₃

#print axioms deep_ratio
#print axioms deep_proportional

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

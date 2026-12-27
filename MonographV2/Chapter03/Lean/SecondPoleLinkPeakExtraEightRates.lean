import SecondPoleLinkPeakExtraWeight

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
noncomputable section
set_option maxHeartbeats 2200000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {a d f t c s μ : K}

structure EightMiddle (v : Valuation K Γ) (a d f t c s : K) : Prop where
  pole : 1<v d
  first : v a^2<v d
  sixth : v f^2<v d^3
  quartic : v d^2<v t
  low : v d*v t<v c
  high : v d*v c<v t^2
  pair : v c^2*v s^2<v d^3*v t^4

namespace EightMiddle
variable (h : EightMiddle v a d f t c s)
include h

theorem large : 1<v t ∧ v t<v c :=
  ⟨(one_lt_pow₀ h.pole (by decide : (2:ℕ)≠0)).trans h.quartic,
    (le_mul_of_one_le_left zero_le h.pole.le).trans_lt h.low⟩

theorem rates : v (t/c)*v d<1 ∧ v (c/t^2)*v d<1 := by
  obtain ⟨t0,c0⟩ := h.large
  constructor
  · rw [map_div₀,div_mul_eq_mul_div,div_lt_one₀ (zero_lt_one.trans (t0.trans c0)),mul_comm]
    exact h.low
  rw [map_div₀,map_pow,div_mul_eq_mul_div,div_lt_one₀ (pow_pos (zero_lt_one.trans t0) _),mul_comm]
  exact h.high

theorem scaled {x : K} (choice : μ=t/c ∨ μ=c/t^2) (e : v x^2<v d^3) :
    v (μ*x)^2<v d := by
  have dp := zero_lt_one.trans h.pole
  have md : v μ*v d<1 := choice.elim (fun z=>z.symm ▸ h.rates.1) (fun z=>z.symm ▸ h.rates.2)
  rw [map_mul,mul_pow]
  refine (mul_le_mul_of_nonneg_left e.le zero_le).trans_lt ?_
  rw [pow_succ (v d) 2,←mul_assoc,←mul_pow]
  exact mul_lt_of_lt_one_left dp (pow_lt_one₀ zero_le md (by decide))

theorem major (choice : μ=t/c ∨ μ=c/t^2) :
    v μ<1 ∧ v μ*v d<1 ∧ v (μ*f)^2<v d ∧ v (μ*(c/t^2)*s)^2<v d := by
  have md : v μ*v d<1 := choice.elim (fun z=>z.symm ▸ h.rates.1) (fun z=>z.symm ▸ h.rates.2)
  refine ⟨(le_mul_of_one_le_right zero_le h.pole.le).trans_lt md,md,h.scaled choice h.sixth,?_⟩
  rw [mul_assoc]
  apply h.scaled choice
  rw [map_mul,map_div₀,map_pow,mul_pow,div_pow,div_mul_eq_mul_div,←pow_mul]
  exact (div_lt_iff₀ (pow_pos (zero_lt_one.trans h.large.1) 4)).mpr h.pair

theorem balance {A : Γ} (choice : μ=t/c ∨ μ=c/t^2) (eq : A^2<v d) :
    v μ*A^2<1 ∧ v μ^3*v f^2<1 ∧ v μ^2*v d^2<1 := by
  obtain ⟨_,md,k,_⟩ := h.major choice
  refine ⟨(mul_le_mul_of_nonneg_left eq.le zero_le).trans_lt md,?_,?_⟩
  · rw [map_mul,mul_pow] at k
    rw [pow_succ' (v μ) 2,mul_assoc]
    exact (mul_le_mul_of_nonneg_left k.le zero_le).trans_lt md
  rw [←mul_pow]
  exact pow_lt_one₀ zero_le md (by decide)

end EightMiddle

theorem eight_extra_exclusive {A B M L : Γ}
    (hl : 0<L) (hm : M<1) (le : L≤A*B) (eq : M*L=A)
    (small : M*A^2<1) : M<B ∧ M*A^2<B := by
  have big : 1<B := by
    by_contra! e
    have a : A<L := eq.symm.trans_lt (mul_lt_of_lt_one_left hl hm)
    exact a.not_ge (le.trans (mul_le_of_le_one_right zero_le e))
  exact ⟨hm.trans big,small.trans big⟩

#print axioms EightMiddle
#print axioms EightMiddle.large
#print axioms EightMiddle.rates
#print axioms EightMiddle.scaled
#print axioms EightMiddle.major
#print axioms EightMiddle.balance
#print axioms eight_extra_exclusive
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

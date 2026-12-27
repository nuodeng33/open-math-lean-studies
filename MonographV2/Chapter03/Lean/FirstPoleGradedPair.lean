import FirstPoleRead

/-! The two components in z = X². In the odd component the factor X
is removed and the coefficient is divided by the chosen scale. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

variable {K : Type} [Field K] {A : ValuationSubring K} {ω : K}

def shadow (A : ValuationSubring K) (ω : K) (p : K[X]) (b : ℕ) :
    (ResidueField A)[X] :=
  ∑ i ∈ Finset.range (p.natDegree+1), C (view A ω p (2*i+b)) * X^i

theorem shadow_coeff (p : K[X]) (b i : ℕ) :
    (shadow A ω p b).coeff i = view A ω p (2*i+b) := by
  rw [shadow,finsetSum_coeff,Finset.sum_eq_single i]
  · rw [coeff_C_mul,coeff_X_pow_self,mul_one]
  · intro j _ h
    rw [coeff_C_mul,coeff_X_pow,ite_eq_right (Ne.symm h),mul_zero]
  intro hi
  have t : p.natDegree < 2*i+b := by
    simp only [Finset.mem_range] at hi
    omega
  rw [view,coeff_eq_zero_of_natDegree_lt t,layer_zero,map_zero,zero_mul,coeff_zero]

theorem shadow_add (hn : ω≠0) {P Q : K[X]}
    (p : (parityGrade A.valuation (A.valuation ω)).Good P)
    (q : (parityGrade A.valuation (A.valuation ω)).Good Q) (b : ℕ) :
    shadow A ω (P+Q) b = shadow A ω P b + shadow A ω Q b := by
  ext i
  rw [coeff_add,shadow_coeff,shadow_coeff,shadow_coeff,view,coeff_add,
    layer_add hn (p _) (q _)]
  rfl

theorem shadow_sub (hn : ω≠0) {P Q : K[X]}
    (p : (parityGrade A.valuation (A.valuation ω)).Good P)
    (q : (parityGrade A.valuation (A.valuation ω)).Good Q) (b : ℕ) :
    shadow A ω (P-Q) b = shadow A ω P b - shadow A ω Q b := by
  ext i
  rw [coeff_sub,shadow_coeff,shadow_coeff,shadow_coeff,view,coeff_sub,
    layer_sub hn (p _) (q _)]
  rfl

section
variable {E : Type} [Field E]

theorem graded_convolution (u v : ℕ → E) (i a b : ℕ)
    (ha : a≤1) (hb : b≤1) :
    (∑ t ∈ Finset.antidiagonal i, u (2*t.1+a)*v (2*t.2+b)) =
    ∑ t ∈ (Finset.antidiagonal (2*i+(a+b))).filter
      (fun t => t.1%2=a ∧ t.2%2=b), u t.1*v t.2 := by
  refine Finset.sum_bij (fun t _ => (2*t.1+a,2*t.2+b)) ?_ ?_ ?_ (by intros; rfl)
  · intro t ht
    simp only [Finset.mem_filter,Finset.mem_antidiagonal] at ht ⊢
    omega
  · intro t _ r _ h
    apply Prod.ext
    · have := congrArg Prod.fst h
      dsimp only at this
      omega
    have := congrArg Prod.snd h
    dsimp only at this
    omega
  intro t ht
  simp only [Finset.mem_filter,Finset.mem_antidiagonal] at ht
  refine ⟨(t.1/2,t.2/2),?_,?_⟩
  · rw [Finset.mem_antidiagonal]
    dsimp only
    omega
  apply Prod.ext <;> dsimp only <;> omega

end

theorem shadow_even_mul (hn : ω≠0) (hs : A.valuation ω<1) {P Q : K[X]}
    (p : (parityGrade A.valuation (A.valuation ω)).Good P)
    (q : (parityGrade A.valuation (A.valuation ω)).Good Q) :
    shadow A ω (P*Q) 0 = shadow A ω P 0 * shadow A ω Q 0 := by
  ext i
  simp only [coeff_mul,shadow_coeff]
  rw [graded_convolution (view A ω P) (view A ω Q) i 0 0 (by decide) (by decide),
    Finset.sum_filter,view,layer_product hn hs p q]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.mem_antidiagonal] at ha
  by_cases e : a.1%2=1 ∧ a.2%2=1
  · rw [ite_eq_left e,ite_eq_right (by omega)]
  rw [ite_eq_right e,ite_eq_left (by omega)]
  rfl

theorem shadow_odd_mul (hn : ω≠0) (hs : A.valuation ω<1) {P Q : K[X]}
    (p : (parityGrade A.valuation (A.valuation ω)).Good P)
    (q : (parityGrade A.valuation (A.valuation ω)).Good Q) :
    shadow A ω (P*Q) 1 =
      shadow A ω P 1 * shadow A ω Q 0 + shadow A ω P 0 * shadow A ω Q 1 := by
  ext i
  simp only [coeff_add,coeff_mul,shadow_coeff]
  rw [graded_convolution (view A ω P) (view A ω Q) i 1 0 (by decide) (by decide),
    graded_convolution (view A ω P) (view A ω Q) i 0 1 (by decide) (by decide),
    Finset.sum_filter,Finset.sum_filter,view,layer_product hn hs p q]
  simp only [Nat.zero_add,Nat.add_zero]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.mem_antidiagonal] at ha
  rw [ite_eq_right (by omega : ¬(a.1%2=1 ∧ a.2%2=1))]
  by_cases e : a.1%2=1 ∧ a.2%2=0
  · rw [ite_eq_left e,ite_eq_right (by omega),add_zero]
    rfl
  rw [ite_eq_right e,ite_eq_left (by omega),zero_add]
  rfl

#print axioms shadow_coeff
#print axioms shadow_add
#print axioms shadow_sub
#print axioms shadow_even_mul
#print axioms shadow_odd_mul
end
end MultiplicationBudget.BReflection.GeometricMass.Tail

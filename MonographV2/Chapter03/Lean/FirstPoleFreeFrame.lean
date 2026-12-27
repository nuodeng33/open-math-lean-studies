import FirstPoleWideFront
import FirstPoleGradedPair

/-! Read the even and the divided odd components of a product at once. The square of the odd coordinate has zero even residue. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]


structure Profile (A : ValuationSubring K) (ω : K) (P : K[X])
    (a b : (ResidueField A)[X]) : Prop where
  grade : (parityGrade A.valuation (A.valuation ω)).Good P
  even : shadow A ω P 0=a
  odd : shadow A ω P 1=b

namespace Profile
variable {A : ValuationSubring K} {ω : K}
variable {P Q : K[X]} {a b c d : (ResidueField A)[X]}

theorem of_good (u : (parityGrade A.valuation (A.valuation ω)).Good P) :
    Profile A ω P (shadow A ω P 0) (shadow A ω P 1) := ⟨u,rfl,rfl⟩

theorem add (p : Profile A ω P a b) (q : Profile A ω Q c d) (n : ω≠0) :
    Profile A ω (P+Q) (a+c) (b+d) := by
  refine ⟨(parityGrade A.valuation (A.valuation ω)).good_add p.grade q.grade,?_,?_⟩
  · rw [shadow_add n p.grade q.grade,p.even,q.even]
  rw [shadow_add n p.grade q.grade,p.odd,q.odd]

theorem sub (p : Profile A ω P a b) (q : Profile A ω Q c d) (n : ω≠0) :
    Profile A ω (P-Q) (a-c) (b-d) := by
  refine ⟨(parityGrade A.valuation (A.valuation ω)).good_sub p.grade q.grade,?_,?_⟩
  · rw [shadow_sub n p.grade q.grade,p.even,q.even]
  rw [shadow_sub n p.grade q.grade,p.odd,q.odd]

theorem mul (p : Profile A ω P a b) (q : Profile A ω Q c d) (n : ω≠0)
    (s : A.valuation ω<1) : Profile A ω (P*Q) (a*c) (b*c+a*d) := by
  refine ⟨(parityGrade A.valuation (A.valuation ω)).good_mul p.grade q.grade,?_,?_⟩
  · rw [shadow_even_mul n s p.grade q.grade,p.even,q.even]
  rw [shadow_odd_mul n s p.grade q.grade,p.even,p.odd,q.even,q.odd]

theorem even_term {x : K} {v : ResidueField A} (h : reads A x v) (i : ℕ) :
    Profile A ω (C x*X^(2*i)) (C v*X^i) 0 := by
  have ok : (parityGrade A.valuation (A.valuation ω)).pure (2*i) x :=
    ⟨h.1,fun r => False.elim (by omega)⟩
  refine ⟨(parityGrade A.valuation (A.valuation ω)).mono ok,?_,?_⟩
  · ext j
    rw [shadow_coeff,view,coeff_C_mul,coeff_X_pow,coeff_C_mul,coeff_X_pow]
    by_cases a : i=j
    · subst j
      simp only [add_zero,ite_true,mul_one,layer_even _ _ (by omega : (2*i)%2=0),h.2]
    rw [ite_eq_right (by omega : 2*j+0≠2*i),ite_eq_right (Ne.symm a),mul_zero,mul_zero,layer_zero]
  ext j
  rw [shadow_coeff,view,coeff_C_mul,coeff_X_pow,ite_eq_right (by omega : 2*j+1≠2*i),
    mul_zero,layer_zero,coeff_zero]

theorem odd_term {x : K} {v : ResidueField A} (n : ω≠0) (s : A.valuation ω≤1)
    (h : reads A (x/ω) v) (i : ℕ) :
    Profile A ω (C x*X^(2*i+1)) 0 (C v*X^i) := by
  have hx : A.valuation x≤A.valuation ω := by
    have a := h.1
    rw [map_div₀] at a
    exact (div_le_one₀ (pos_of_ne_zero (A.valuation.ne_zero_iff.mpr n))).mp a
  have ok : (parityGrade A.valuation (A.valuation ω)).pure (2*i+1) x :=
    ⟨hx.trans s,fun _ => hx⟩
  refine ⟨(parityGrade A.valuation (A.valuation ω)).mono ok,?_,?_⟩
  · ext j
    rw [shadow_coeff,view,coeff_C_mul,coeff_X_pow,ite_eq_right (by omega : 2*j+0≠2*i+1),
      mul_zero,layer_zero,coeff_zero]
  ext j
  rw [shadow_coeff,view,coeff_C_mul,coeff_X_pow,coeff_C_mul,coeff_X_pow]
  by_cases a : i=j
  · subst j
    simp only [ite_true,mul_one,layer_odd _ _ (by omega : (2*i+1)%2=1),h.2]
  rw [ite_eq_right (by omega : 2*j+1≠2*i+1),ite_eq_right (Ne.symm a),mul_zero,mul_zero,layer_zero]

theorem const {x : K} {v : ResidueField A} (h : reads A x v) : Profile A ω (C x) (C v) 0 := by
  simpa only [Nat.mul_zero,pow_zero,mul_one] using even_term (ω:=ω) h 0

theorem two : Profile A ω (2:K[X]) 2 0 := by
  have u : reads A (1:K) 1 := ⟨(map_one _).le,red_one _⟩
  simpa only [mul_one,map_ofNat] using const (ω:=ω) u.twice

#print axioms mul
#print axioms even_term
#print axioms odd_term
end Profile
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail

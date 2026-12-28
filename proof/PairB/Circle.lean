module

public import PairB.Homogeneous

/-! The unit circle combines the finite and the infinite parameter without adding real solutions. -/
@[expose] public section
namespace MultiplicationBudget.PairB
open Polynomial ABCCommon Filter Topology Set
noncomputable section

def circle : Set (ℝ × ℝ) := {u | u.1^2+u.2^2 = 1}

def test (z : Data) (p q : ℝ) :=
  q*z.2.1 2+p*z.1 4 = 0 ∧ q*z.2.1 3+p*z.1 7 = 0 ∧ parallel (x z) (hom z p q)

variable {z : Data} {v w : Triple} {b B t : ℝ}

theorem parallel_smul (ht : t ≠ 0) :
    parallel v (t • w) ↔ parallel v w := by
  have eq (i j : Fin 3) : v i*(t • w) j = t*(v i*w j) := by
    simp only [Pi.smul_apply,smul_eq_mul];ring
  simp only [parallel,eq,mul_right_inj' ht]

lemma test_zero {p : ℝ} (hp : p ≠ 0) :
    test z p 0 ↔ infiniteTrial z := by
  rw [test,hom_zero,parallel_smul (pow_ne_zero _ hp)]
  simp [infiniteTrial,hp]

lemma test_finite {q : ℝ} (hq : q ≠ 0) :
    test z (b*q) q ↔ finiteTrial z b := by
  rw [test,hom_chart,parallel_smul (neg_ne_zero.mpr (pow_ne_zero _ hq))]
  have eq (u v : ℝ) : q*u+b*q*v=0 ↔ u = -v*b := by
    rw [show q*u+b*q*v=q*(u-(-v*b)) by ring,mul_eq_zero,sub_eq_zero,or_iff_right hq]
  rw [eq,eq,finiteTrial,linear,and_assoc]

lemma on_circle (b : ℝ) : ∃ q : ℝ, q ≠ 0 ∧ (b*q,q) ∈ circle := by
  have hi : 0 < b^2+1 := by positivity
  refine ⟨(Real.sqrt (b^2+1))⁻¹,by positivity,?_⟩
  change (b * (Real.sqrt _)⁻¹)^2 + (Real.sqrt _)⁻¹^2 = (1:ℝ)
  rw [mul_pow,inv_pow,Real.sq_sqrt hi.le]
  field_simp

theorem circle_iff (z : Data) :
    criterion z ↔ ∃ u ∈ circle, test z u.1 u.2 := by
  constructor
  · rintro (⟨b,h⟩|h)
    · obtain ⟨q,hq,hs⟩ := on_circle b
      exact ⟨_,hs,(test_finite hq).mpr h⟩
    exact ⟨(1,0),by simp [circle],(test_zero one_ne_zero).mpr h⟩
  rintro ⟨⟨p,q⟩,hs,ht⟩
  change p^2+q^2 = 1 at hs
  change test z p q at ht
  by_cases h : q = 0
  · subst q
    exact .inr ((test_zero (by intro he;simp [he] at hs : p ≠ 0)).mp ht)
  exact .inl ⟨p/q,(test_finite h).mp (by rwa [div_mul_cancel₀ _ h])⟩

lemma circle_compact : IsCompact circle := by
  apply IsCompact.of_isClosed_subset
    (isCompact_Icc (a := ((-1,-1) : ℝ × ℝ)) (b := (1,1)))
  · exact isClosed_eq (by fun_prop) continuous_const
  rintro ⟨p,q⟩ h
  change p^2+q^2 = 1 at h
  change (-1 ≤ p ∧ -1 ≤ q) ∧ (p ≤ 1 ∧ q ≤ 1)
  constructor <;> constructor <;> nlinarith

end
end MultiplicationBudget.PairB

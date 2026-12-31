import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! Independent diagonal changes of variables on genuine polynomials. -/
namespace PhaseAction
open MvPolynomial
noncomputable section

variable {K I G : Type*} [Field K] [Group G] (θ : I → G →* K)

def act (g : G) : MvPolynomial I K →+* MvPolynomial I K :=
  eval₂Hom C (fun i => C (θ i g) * X i)

def frequency (m : I →₀ ℕ) (g : G) : K :=
  m.prod fun i n => θ i g ^ n

theorem actC (g : G) (a : K) : act θ g (C a) = C a := by
  exact eval₂Hom_C _ _ _

theorem onTerm (g : G) (m : I →₀ ℕ) (a : K) :
    act θ g (monomial m a) = monomial m (a * frequency θ m g) := by
  rw [act,eval₂Hom_monomial,monomial_eq,map_mul]
  simp_rw [mul_pow, Finsupp.prod_mul]
  unfold frequency Finsupp.prod
  rw [map_prod]
  simp only [map_pow,mul_assoc]

theorem onCoeff (g : G) (P : MvPolynomial I K) (m : I →₀ ℕ) :
    (act θ g P).coeff m = P.coeff m * frequency θ m g := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial b a =>
    rw [onTerm,coeff_monomial,coeff_monomial]
    by_cases h : m = b <;> simp [h]
  | add P Q hp hq => simp [hp,hq,add_mul]

theorem one (P : MvPolynomial I K) : act θ 1 P = P := by
  apply MvPolynomial.ext
  intro m
  simp [onCoeff,frequency]

theorem compose (g h : G) (P : MvPolynomial I K) :
    act θ g (act θ h P) = act θ (g*h) P := by
  apply MvPolynomial.ext
  intro m
  simp only [onCoeff,frequency,map_mul,mul_pow,Finsupp.prod_mul]
  rw [mul_assoc,mul_comm (m.prod fun i n => θ i h ^ n)]

theorem back (g : G) (P : MvPolynomial I K) : act θ g⁻¹ (act θ g P) = P := by
  rw [compose,inv_mul_cancel,one]

theorem inj (g : G) : Function.Injective (act θ g) := by
  intro P Q e
  exact (back θ g P).symm.trans ((congrArg (act θ g⁻¹) e).trans (back θ g Q))

theorem nonzero (g : G) {P : MvPolynomial I K} (hp : P ≠ 0) : act θ g P ≠ 0 := by
  intro h
  exact hp (inj θ g (h.trans (map_zero (act θ g)).symm))

theorem same (g h : G) (P : MvPolynomial I K) (e : act θ g P = act θ h P)
    (m : I →₀ ℕ) (hm : m ∈ P.support) : frequency θ m g = frequency θ m h := by
  apply mul_left_cancel₀ (mem_support_iff.mp hm)
  rw [← onCoeff, ← onCoeff,e]

end
end PhaseAction

import KSFullDgAssociative

namespace KSDg
open KSKoszul KSUnary
open scoped Matrix Manifold ContDiff
noncomputable section

variable {R A B C E : Type} [CommRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup E] [Module R E]

open KSOperator (sheet profile)
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (f : Box X → A →ₗ[R] B) (g : Box Y → B →ₗ[R] C)

theorem signedGrade (p q : ℕ) (x : Box Y) :
    neg ((p+1+p)*q) • sheet q x = parity (sheet q x) := by
  have e : neg ((p+1+p)*q) = neg q := by
    rw [show (p+1+p)*q=q+2*(p*q) by ring,offset]
  rw [e]
  funext i
  rw [Pi.smul_apply,KSOperator.parityAt]
  by_cases h : q = horizontal i
  · subst q
    fin_cases i <;> simp [neg,horizontal]
  simp [sheet,h]

def full (x : Word → Box X) (y : Word → Box Y) (n : ℕ) (s : Word) :=
  ∑ p : Fin 3,
    if (p:ℕ) ≤ n then
      graded ((p:ℕ)+1) p (n-p) (fun t => f (sheet p (x t))) (fun t => g (sheet (n-p) (y t))) s
    else 0

theorem expanded (z : g 0 = 0) (sg : ∀ k : ℤ, ∀ u, g (k • u)=k • g u)
    (x : Word → Box X) (y : Word → Box Y) (n : ℕ) (s : Word) :
    full f g x y n s = ∑ p : Fin 3,
      (g (parity (profile n p (y (advance p s))))).comp (f (sheet p (x s))) := by
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : (p:ℕ) ≤ n
  · have u : profile n p (y (advance p s)) = sheet (n-p) (y (advance p s)) := by
      funext i
      unfold sheet profile
      simp only [show n = p + horizontal i ↔ n-p = horizontal i by omega]
    rw [ite_eq_left h,terms,←LinearMap.smul_comp,←sg,signedGrade,u]
  have u : profile n p (y (advance p s)) = 0 := by
    funext i
    rw [profile,ite_eq_right (by omega)]
    rfl
  have k : parity (0 : Box Y) = 0 := by funext i; fin_cases i <;> simp [parity]
  rw [ite_eq_right h,u,k,z,LinearMap.zero_comp]

end
end KSDg
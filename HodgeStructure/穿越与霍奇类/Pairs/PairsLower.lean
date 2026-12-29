import PairsJet

noncomputable section
namespace RootBudget
open Polynomial
variable {K : Type} [Field K]
variable {n m : ℕ} {a b c : K[X]}

variable {r : ℕ} {p q u : ℕ → K[X]} {s : K[X]}

theorem coeffAtZero (hs : IsRootJet n s) (hn : 1 ≤ n) (h : X^n ∣ a - s*b) :
    a.eval 0 = b.eval 0 := by
  have hv := X_pow_dvd_iff.mp h 0 hn
  rwa [coeff_zero_eq_eval_zero,eval_sub,eval_mul,hs.1,one_mul,sub_eq_zero] at hv

theorem recoverRoot (hs : IsRootJet n s) (hn : 1 ≤ n)
    (h : X^n ∣ a - s*b) (hb : b.eval 0 ≠ 0) :
    SameRoot n a b := by
  refine ⟨coeffAtZero hs hn h,hb,?_⟩
  unfold Contact
  rw [show a^2-(1+X)*b^2 = (a-s*b)*(a+s*b)+(s^2-(1+X))*b^2 by ring]
  exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_left hs.2 _)

theorem recoverTwo (hs : IsRootJet n s) (hn : 1 ≤ n)
    (h : X^n ∣ a - s*b) (g : X^n ∣ b - s*c) (hb : b.eval 0 ≠ 0) :
    Both n a b c := by
  have hne : c.eval 0 ≠ 0 := by rw [←coeffAtZero hs hn g]; exact hb
  refine ⟨recoverRoot hs hn h hb,recoverRoot hs hn g hne,?_⟩
  rw [show a-(1+X)*c = (a-s*b)+s*(b-s*c)+(s^2-(1+X))*c by ring]
  exact dvd_add (dvd_add h (dvd_mul_of_dvd_right g _)) (dvd_mul_of_dvd_left hs.2 _)

theorem topWitness (hn : 1 ≤ n) (hq : q 0 ≠ 0) :
    (stripe n (q 0).natDegree q).eval 0 ≠ 0 := by
  rw [stripeZero _ _ hn]
  exact leadingCoeff_ne_zero.mpr hq

theorem movingLower (hs : IsRootJet n s) (hn : 1 ≤ n)
    (hq : q 0 ≠ 0) (h : Jet n s p q) (hp : Cap n m p) (hb : Cap n m q) :
    n + 2 * (q 0).natDegree ≤ 2*m+1 := by
  have ht := recoverRoot hs hn (stripeTransfer h _) (topWitness hn hq)
  have hd := oneLimit ht (stripeBound hp _) (stripeBound hb _)
  have := hb 0 hn
  omega

theorem sharedLower (hs : IsRootJet n s) (hn : 2 ≤ n)
    (hq : q 0 ≠ 0) (h : Jet n s p q) (g : Jet n s q u)
    (hp : Cap n m p) (hb : Cap n m q) (hu : Cap n m u) :
    n + 2 * (q 0).natDegree ≤ 2*m := by
  have hi : 1 ≤ n := by omega
  have ht := recoverTwo hs hi (stripeTransfer h _) (stripeTransfer g _) (topWitness hi hq)
  have hd := bothLimit ht (stripeBound hp _) (stripeBound hb _) (stripeBound hu _) hn
  have := hb 0 hi
  omega


end RootBudget

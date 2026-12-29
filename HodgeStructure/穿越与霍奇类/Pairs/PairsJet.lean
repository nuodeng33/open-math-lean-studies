import PairsDiag
import Mathlib.Algebra.Polynomial.RingDivision

noncomputable section
namespace RootBudget
open Polynomial
variable {K : Type} [Field K]
variable {n m : ℕ} {a b c : K[X]}

variable {r : ℕ} {p q u : ℕ → K[X]} {s : K[X]}

def IsRootJet (n : ℕ) (s : K[X]) := s.eval 0 = 1 ∧ X^n ∣ s^2 - (1+X)

theorem rootJetExists (K : Type) [Field K] [NeZero (2:K)] (n : ℕ) :
    ∃ s : K[X], IsRootJet n s := by
  induction n with
  | zero => exact ⟨1,by simp [IsRootJet]⟩
  | succ n ih =>
    obtain ⟨s,hs,h⟩ := ih
    let e := s^2 - (1+X)
    let a : K[X] := C (2⁻¹:K)
    have ha : (2:K[X]) * a = 1 := by
      have hh := congrArg (C : K →+* K[X]) (mul_inv_cancel₀ (two_ne_zero : (2:K) ≠ 0))
      simpa only [map_mul,map_ofNat,map_one] using hh
    have hz : e.eval 0 = 0 := by simp [e,hs]
    refine ⟨s-a*e, by simp [hs,hz],?_⟩
    have hd : X ∣ (1-s+a^2*e) := by rw [X_dvd_iff,coeff_zero_eq_eval_zero]; simp [hs,hz]
    have ht : (s-a*e)^2 - (1+X) = e * (1-s+a^2*e) := by
      calc
        _ = e * (1-2*a*s+a^2*e) := by unfold e; ring
        _ = _ := by rw [ha,one_mul]
    rw [ht,pow_succ]
    exact mul_dvd_mul h hd

theorem noRootFactor {p q : K[X]} (hq : q.eval 0 ≠ 0)
    (h : X^n ∣ p * q) : X^n ∣ p := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    have hq' : ¬X ∣ q := by rwa [X_dvd_iff,coeff_zero_eq_eval_zero]
    have hp := (prime_X.dvd_or_dvd ((dvd_pow_self X (by omega : n+1 ≠ 0)).trans h)).resolve_right hq'
    obtain ⟨b,rfl⟩ := hp
    rw [pow_succ',mul_assoc] at h
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih ((mul_dvd_mul_iff_left (X_ne_zero)).mp h))

theorem rootDivide [NeZero (2:K)] (hs : IsRootJet n s) (h : SameRoot n a b) :
    X^n ∣ a - s*b := by
  have hn : (a+s*b).eval 0 ≠ 0 := by
    rw [eval_add,eval_mul,h.1,hs.1,one_mul,←two_mul]
    exact mul_ne_zero two_ne_zero h.2.1
  apply noRootFactor hn
  rw [show (a-s*b)*(a+s*b) = (a^2-(1+X)*b^2)-(s^2-(1+X))*b^2 by ring]
  exact dvd_sub h.2.2 (dvd_mul_of_dvd_left hs.2 _)


end RootBudget

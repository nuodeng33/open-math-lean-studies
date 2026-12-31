import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace LocalFifth

open Polynomial

variable {K : Type*} [Field K]

theorem minors (u v w : K[X]) {d l : ℕ} {s : Finset K}
    (hu : u.natDegree + d + 2 ≤ l) (hv : v.natDegree + d + 1 ≤ l)
    (hw : w.natDegree + d ≤ l)
    (len : l ≤ 2*d+1 ∧ s.card = l ∨ l ≤ 2*d ∧ s.card+1 = l)
    (hz : ∀ t ∈ s, eval t u * eval t w = (eval t v)^2) :
    u*w = v^2 := by
  apply sub_eq_zero.mp
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ s
  · intro t ht
    simp only [eval_sub,eval_mul,eval_pow,hz t ht,sub_self]
  · apply lt_of_le_of_lt (natDegree_sub_le _ _)
    have a := natDegree_mul_le (p:=u) (q:=w)
    rw [natDegree_pow]
    omega

theorem vertical {x a b : K} (h : a * (a*x^2+2*b*x) = (a*x+b)^2) :
    b = 0 := by
  have ht : b^2=0 := by linear_combination -h
  exact sq_eq_zero_iff.mp ht

theorem coupled {x y a b : K} (hxy : x ≠ y)
    (h : (a+b) * (a*x^2+b*y^2) = (a*x+b*y)^2) : a = 0 ∨ b = 0 := by
  have ht : a*b*(x-y)^2 = 0 := by linear_combination h
  exact mul_eq_zero.mp ((mul_eq_zero.mp ht).resolve_right
    (pow_ne_zero _ (sub_ne_zero.mpr hxy)))

theorem derivative (u v w : K[X]) {d l : ℕ} {s : Finset K}
    (hu : u.natDegree + d + 2 ≤ l) (hv : v.natDegree + d + 1 ≤ l)
    (hw : w.natDegree + d ≤ l)
    (hlen : l ≤ 2*d) (hrows : s.card+1 = l)
    (hz : ∀ t ∈ s, eval t u * eval t w = (eval t v)^2)
    (t x a b : K) (h₁ : eval t u = a) (h₂ : eval t v = a*x+b)
    (h₃ : eval t w = a*x^2 + 2*b*x) : b = 0 := by
  have h := congrArg (eval t) (minors u v w hu hv hw (.inr ⟨hlen,hrows⟩) hz)
  rw [eval_mul,eval_pow,h₁,h₂,h₃] at h
  exact vertical h

theorem degree_cost {d l n j : ℕ} (hlen : l ≤ 2*d+1)
    (hfac : 2*j + d + 2 ≤ l) (hpt : d+1+2*j ≤ n) :
    (j+1)^2 < j*(j-1)+n ∨ j = 0 := by
  rcases Nat.eq_zero_or_pos j with rfl|h
  · exact Or.inr rfl
  left
  have h₀ : j * (j-1) + 3*j + 1 = (j+1)^2 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
    ring
  rw [← h₀]
  omega

end LocalFifth

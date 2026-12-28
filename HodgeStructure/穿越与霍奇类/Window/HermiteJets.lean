import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

open Polynomial

namespace AffineLift

noncomputable section

/-- Multiplicity conditions at zero and one, independent of the input matrix. -/
def Jets (q : ℕ) (f : ℤ[X]) : Prop :=
  X ^ (q + 1) ∣ f ∧ (X - 1) ^ (q + 1) ∣ f - 1

def block (j : ℕ) : ℤ[X] := X ^ j * (X - 1) ^ j

theorem block_coprime (i j : ℕ) : IsCoprime ((X : ℤ[X]) ^ i) ((X - 1) ^ j) := by
  apply IsCoprime.pow
  exact ⟨1, -1, by ring⟩

theorem block_monic (j : ℕ) : (block j).Monic := by
  have h : (X - 1 : ℤ[X]).Monic := by simpa using monic_X_sub_C (1 : ℤ)
  exact (monic_X.pow j).mul (h.pow j)

theorem block_degree (j : ℕ) : (block j).natDegree = 2 * j := by
  have h : (X - 1 : ℤ[X]).Monic := by simpa using monic_X_sub_C (1 : ℤ)
  have e : (X - 1 : ℤ[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1 : ℤ)
  unfold block
  rw [natDegree_mul (monic_X.pow j).ne_zero (h.pow j).ne_zero,
    natDegree_X_pow, natDegree_pow, e]
  omega

theorem exists_jets (q : ℕ) : ∃ f : ℤ[X], Jets q f ∧ f.natDegree ≤ 2 * q + 1 := by
  obtain ⟨a,b,hab⟩ := block_coprime (q+1) (q+1)
  let p := a * X ^ (q+1)
  let s := block (q+1)
  let f := p %ₘ s
  have e : f = p - s * (p /ₘ s) := eq_sub_of_add_eq (modByMonic_add_div p s)
  refine ⟨f, ⟨?_, ?_⟩, ?_⟩
  · rw [e]
    exact dvd_sub (dvd_mul_left _ _) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  · rw [e, sub_right_comm]
    have e' : p - 1 = -(b * (X - 1) ^ (q+1)) := by
      unfold p
      linear_combination hab
    rw [e']
    exact dvd_sub (dvd_neg.mpr (dvd_mul_left _ _))
      (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  · have hd : s.natDegree = 2 * (q+1) := block_degree _
    have hs : s ≠ 1 := by
      intro ho
      rw [ho, natDegree_one] at hd
      omega
    have lt : f.natDegree < s.natDegree := natDegree_modByMonic_lt p (block_monic _) hs
    omega

def hermite (q : ℕ) := (exists_jets q).choose

theorem hermite_jets (q : ℕ) : Jets q (hermite q) := (exists_jets q).choose_spec.1

theorem Jets.values {q : ℕ} {f : ℤ[X]} (h : Jets q f) : f.eval 0 = 0 ∧ f.eval 1 = 1 := by
  constructor
  · obtain ⟨a,e⟩ := h.1
    rw [e]
    simp
  · obtain ⟨a,e⟩ := h.2
    rw [eq_add_of_sub_eq e]
    simp

theorem deriv_factor {a f : ℤ[X]} {q : ℕ} (h : a ^ (q+1) ∣ f) :
    a ^ q ∣ derivative f := by
  obtain ⟨u,rfl⟩ := h
  rw [derivative_mul, derivative_pow_succ, pow_succ]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
    (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)

theorem Jets.min_degree {q : ℕ} {f : ℤ[X]} (h : Jets q f) :
    2 * q + 1 ≤ f.natDegree := by
  have hdeg : f.natDegree ≠ 0 := by
    intro e
    obtain ⟨h0,h1⟩ := h.values
    rw [eq_C_of_natDegree_eq_zero e, eval_C] at h0 h1
    exact zero_ne_one (h0.symm.trans h1)
  have h₂ : (X - 1) ^ q ∣ f.derivative := by simpa using deriv_factor h.2
  have h₃ : block q ∣ f.derivative :=
    (block_coprime q q).mul_dvd (deriv_factor h.1) h₂
  have lo := natDegree_le_of_dvd h₃ (derivative_ne_zero.mpr hdeg)
  rw [block_degree] at lo
  have hi := natDegree_derivative_lt hdeg
  omega

theorem hermite_degree (q : ℕ) : (hermite q).natDegree = 2 * q + 1 :=
  le_antisymm (exists_jets q).choose_spec.2 (hermite_jets q).min_degree

end
end AffineLift

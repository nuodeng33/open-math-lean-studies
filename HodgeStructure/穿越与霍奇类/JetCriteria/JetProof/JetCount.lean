import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card

/-! The two blocks of exponents in the small linear system. -/
namespace JetCount
open Finset

theorem cap {n D : ℕ} (v : Fin n → ℕ) (hv : ∀ i, v i ≤ D) :
    ∑ i, v i ≤ n * D := by
  calc
    _ ≤ ∑ _i : Fin n, D := Finset.sum_le_sum fun i _ => hv i
    _ = _ := by simp

theorem factor {p D : ℕ} (hp : 2 ≤ p) (hd : (p+2)*(2*p) < D + (p-1))
    (a : Fin (p+2) → ℕ) (b : Fin (p-1) → ℕ)
    (hb : ∀ i, b i < D)
    (hz : (∑ i, a i) + (∑ i, b i) = p*D) :
    ∃ i, 2*p+1 ≤ a i := by
  by_contra! h
  have ha := cap a (D:=2*p) (fun i => by have := h i; omega)
  have hc := cap b (D:=D-1) (fun i => by have := hb i; omega)
  have hd' : 0 < D := by
    have hh := Nat.mul_le_mul_right (2*p) (show 1 ≤ p+2 by omega)
    omega
  have he : (p-1)*(D-1) + (p-1) + D = p * D := by
    rw [← Nat.mul_succ, show (D-1).succ = D by omega, ← Nat.succ_mul, show (p-1).succ = p by omega]
  omega

end JetCount

import OddSliceTrace
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! A sum of arbitrarily many Newton equations on a path. Each equation
uses two final slots. The coefficient of an internal variable is shared. -/
namespace TraceArc
open Finset OddSlice
variable {R I : Type*} [CommRing R] [Fintype I]

def edge (p : ℕ) (u : I → R) (a b x y : R) : R :=
  (∑ i, u i ^ p) - p * (a*b) * x * y * ∏ i, u i

theorem edge_value (p : ℕ) (hp : p % 2 = 1) (hi : Fintype.card I + 2 = p)
    (u : I → R) (a b x y : R)
    (he : lowerOdd (append (append u (a*x)) (b*y)) p) :
    edge p u a b x y = -((a*x)^p+(b*y)^p) := by
  have e := eliminate p hp hi u _ _ _ _ rfl rfl he
  rw [root_formula] at e
  unfold edge
  convert e using 1
  ring

def total (n p : ℕ) (u : ℕ → I → R) (a b v : ℕ → R) : R :=
  ∑ i ∈ range n, (v i ^ p + edge p (u i) (a i) (b i) (v i) (v (i+1)))

theorem telescope (n p : ℕ) (hp : p % 2 = 1) (hi : Fintype.card I + 2 = p)
    (u : ℕ → I → R) (a b v : ℕ → R)
    (he : ∀ i, i ≤ n → lowerOdd
      (append (append (u i) (a i*v i)) (b i*v (i+1))) p)
    (hs : ∀ i, i < n → b i ^ p + a (i+1) ^ p = 1) :
    total (n+1) p u a b v =
      (1-a 0 ^ p) * v 0 ^ p - b n ^ p * v (n+1) ^ p := by
  induction n with
  | zero =>
    rw [total, sum_range_succ, sum_range_zero, zero_add, edge_value p hp hi _ _ _ _ _ (he 0 (le_refl 0)),
      mul_pow, mul_pow]
    ring
  | succ n ih =>
    have prev := ih (fun i h => he i (by omega)) (fun i h => hs i (by omega))
    unfold total at prev ⊢
    rw [sum_range_succ, prev, edge_value p hp hi _ _ _ _ _ (he (n+1) (le_refl _)),
         mul_pow, mul_pow]
    have h := hs n (by omega)
    rw [show a (n+1)^p = 1-b n^p by rw [← h]; abel]
    ring

theorem closed (n p : ℕ) (hp : p % 2 = 1) (hi : Fintype.card I + 2 = p)
    (u : ℕ → I → R) (a b v : ℕ → R)
    (he : ∀ i, i ≤ n → lowerOdd
      (append (append (u i) (a i*v i)) (b i*v (i+1))) p)
    (hs : ∀ i, i < n → b i ^ p + a (i+1) ^ p = 1)
    (hc : v (n+1) = v 0) :
    total (n+1) p u a b v = (1-a 0 ^ p-b n ^ p) * v 0 ^ p := by
  rw [telescope n p hp hi u a b v he hs, hc]
  ring

end TraceArc

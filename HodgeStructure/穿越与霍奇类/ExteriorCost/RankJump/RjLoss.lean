import RjSplit
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace RankJump

variable {τ : Type} [Fintype τ]

def price (b g : ℕ) : ℕ := if g < b then 22 else 0

theorem budget (b g : τ → ℕ) (n : ℕ)
    (width : ∀ i, b i ≤ 3) (gain : ∀ i, g i ≤ b i)
    (short : ∑ i, price (b i) (g i) ≤ 3*n) :
    22*(∑ i, b i) ≤ 22*(∑ i, g i) + 9*n := by
  have e (i : τ) : 22*b i ≤ 22*g i + 3*price (b i) (g i) := by
    have a := width i
    have c := gain i
    unfold price
    split <;> omega
  have t := Finset.sum_le_sum (s := Finset.univ) (fun i _ => e i)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum] at t
  omega

structure Counts (τ : Type) [Fintype τ] where
  N : ℕ
  d : ℕ
  m : ℕ
  a : ℕ
  s : ℕ
  other : ℕ
  dim : ℕ
  z : ℕ
  u : τ → ℕ
  v : τ → ℕ
  cap : ℕ
  cells : m = a + other + 2*s
  large : N > 100*cap + 100
  enough : m ≥ N
  high : 2 ≤ d ∧ 20*d < N
  full : ∑ i, u i = 2*a + other + 3*s
  known : (∑ i, v i) + z = N + 1
  room : dim + (∑ i, v i) ≤ ∑ i, u i
  width : ∀ i, u i ≤ 3
  gain : ∀ i, v i ≤ u i
  limit : z > cap → ∑ i, price (u i) (v i) ≤ 3*m

namespace Counts

variable (t : Counts τ)

def charge := t.other + t.s

theorem gap (h : t.m ≤ 2*t.dim) : t.z ≤ t.cap := by
  by_contra! a
  have b := budget t.u t.v _ t.width t.gain (t.limit a)
  have c := t.room
  have d := t.large
  have e := t.enough
  omega

theorem line : t.N + t.dim + t.charge + 1 ≤ 2*t.m + t.z := by
  have u := t.full
  have v := t.known
  have r := t.room
  have e := t.cells
  unfold charge
  omega

end Counts
end RankJump

import KSFinalRpSelect
import Mathlib.LinearAlgebra.Lagrange

namespace KSFinal
noncomputable section
namespace RamifiedPattern
open RamifiedJet

variable {K : Type} [Field K] {q n e a b m N H : ℕ}
open scoped Classical
open Polynomial



abbrev Table (m n : ℕ) := Fin m → Finset (Fin n)

def digit (i : Fin n) (j : Fin m) (K : Type) [Field K] (A : Table m n) : K :=
  if i ∈ A j then 1 else 0

def column (l : Table m n → K) (i : Fin n) (j : Fin m) : K[X] :=
  Lagrange.interpolate Finset.univ l (digit i j K)

theorem unpack {l : Table m n → K} (hl : Function.Injective l)
    (i : Fin n) (j : Fin m) (A : Table m n) :
    (column l i j).eval (l A) = digit i j K A :=
  Lagrange.eval_interpolate_at_node _ hl.injOn (Finset.mem_univ A)

theorem weight {l : Table m n → K} (hl : Function.Injective l)
    (i : Fin n) (j : Fin m) {d : ℕ} (hd : d ∈ (column l i j).support) :
    d < Fintype.card (Table m n) := by
  have hdeg : (column l i j).degree < ↑(Finset.univ : Finset (Table m n)).card :=
    Lagrange.degree_interpolate_lt _ hl.injOn
  have h := ((column l i j).le_degree_of_mem_supp _ hd).trans_lt hdeg
  rw [Nat.cast_withBot,Nat.cast_withBot,WithBot.coe_lt_coe,Finset.card_univ] at h
  exact h

/-- A polynomial in two variables with no division. The variable v
will be restricted to a high-order graph over u. -/
def joint {R : Type*} [CommRing R] (f : K →+* R) (p : K[X]) (N r : ℕ)
    (u v : R) : R :=
  ∑ d ∈ p.support, f (p.coeff d) * u ^ (N - r*d) * v ^ d

theorem on_curve {R : Type*} [CommRing R] (f : K →+* R) (p : K[X])
    {r : ℕ} (hn : ∀ d ∈ p.support, r*d ≤ N) (u : R) (z : K) :
    joint f p N r u (f z * u ^ r) = f (p.eval z) * u ^ N := by
  rw [joint,eval_eq_sum,Polynomial.sum,map_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d hd
  rw [mul_pow,← pow_mul,map_mul,map_pow]
  calc
    _ = f (p.coeff d) * (f z)^d * (u ^ (N-r*d) * u ^ (r*d)) := by ring
    _ = _ := by rw [← pow_add,Nat.sub_add_cancel (hn d hd)]

end RamifiedPattern
end
end KSFinal

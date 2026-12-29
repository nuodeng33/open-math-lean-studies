import PairsBudget
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Coeff

noncomputable section
namespace RootBudget
open Polynomial
variable {K : Type} [Field K]
variable {n m : ℕ} {a b c : K[X]}

variable {r : ℕ} {p q u : ℕ → K[X]} {s : K[X]}

def Jet (n : ℕ) (s : K[X]) (p q : ℕ → K[X]) : Prop :=
  ∀ j < n, p j = ∑ z ∈ Finset.antidiagonal j, C (s.coeff z.1) * (X^z.1 * q z.2)

def Cap (n m : ℕ) (p : ℕ → K[X]) : Prop := ∀ i < n, (p i).natDegree ≤ m

def stripe (n r : ℕ) (p : ℕ → K[X]) : K[X] :=
  ∑ j ∈ Finset.range n, C ((p j).coeff (r+j)) * X^j

theorem stripeCoeff (n r : ℕ) (p : ℕ → K[X]) (j : ℕ) :
    (stripe n r p).coeff j = if j < n then (p j).coeff (r+j) else 0 := by
  simp [stripe]

theorem stripeZero (p : ℕ → K[X]) (r : ℕ) (hn : 1 ≤ n) :
    (stripe n r p).eval 0 = (p 0).coeff r := by
  rw [←coeff_zero_eq_eval_zero,stripeCoeff,ite_eq_left (by omega),add_zero]

theorem stripeBound (hp : Cap n m p) (r : ℕ) : (stripe n r p).natDegree ≤ m-r := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [stripeCoeff]
  split
  · rename_i h
    exact coeff_eq_zero_of_natDegree_lt ((hp j h).trans_lt (by omega))
  · rfl

theorem stripeTransfer (h : Jet n s p q) (r : ℕ) :
    X^n ∣ stripe n r p - s * stripe n r q := by
  rw [X_pow_dvd_iff]
  intro j hj
  rw [coeff_sub,sub_eq_zero,coeff_mul,stripeCoeff,ite_eq_left hj,h j hj,finsetSum_coeff]
  refine Finset.sum_congr rfl fun z hz => ?_
  have he := Finset.mem_antidiagonal.mp hz
  rw [coeff_C_mul,stripeCoeff,ite_eq_left (by omega : z.2 < n),
    show r+j = r+z.2+z.1 by omega,coeff_X_pow_mul]


end RootBudget

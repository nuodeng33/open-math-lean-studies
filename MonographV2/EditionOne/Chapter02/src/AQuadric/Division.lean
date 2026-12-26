module

public import AQuadric.Input
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Tactic.NormNum

/-! A-QUADRIC-INFINITY. The two source polynomials, the quartic divisor, and its long-division recurrence. -/
@[expose] public section
namespace MultiplicationBudget.AQuadric
noncomputable section

namespace Input

open Polynomial
variable {𝕜 : Type*} [Field 𝕜] (d : Input 𝕜)
    {p q : 𝕜[X]} {m n : ℕ}

def series (a : ℕ → 𝕜) (n : ℕ) := ∑ i ∈ Finset.range n, C (a i)*X^i

lemma series_get (a : ℕ → 𝕜) (n i : ℕ) :
    (series a n).coeff i = if i < n then a i else 0 := by
  simp [series,coeff_X_pow]

lemma series_cap (a : ℕ → 𝕜) (n : ℕ) : (series a n).natDegree ≤ n-1 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [series_get,ite_eq_right (by omega)]

def target := X^16 + series d.S 15
def residuePart := series d.R 16
def four : 𝕜[X] := X^4+C d.a*X^2+C d.b*X

lemma target_top : d.target.Monic ∧ d.target.natDegree = 16 := by
  have he : (series d.S 15).natDegree < 16 := (series_cap ..).trans_lt (by decide)
  exact ⟨monic_X_pow_add (degree_le_natDegree.trans_lt (by exact_mod_cast he)),
    by rw [target,natDegree_add_eq_left_of_natDegree_lt
      (by rw [natDegree_X_pow];exact he),natDegree_X_pow]⟩

lemma four_top : d.four.Monic ∧ d.four.natDegree = 4 := by
  have he : (C d.a*X^2+C d.b*X : 𝕜[X]).natDegree < 4 := by
    exact (natDegree_add_le ..).trans_lt (max_lt
      ((natDegree_C_mul_le ..).trans_lt ((natDegree_X_pow 2).trans_lt (by decide)))
      ((natDegree_C_mul_le ..).trans_lt (natDegree_X.trans_lt (by decide))))
  rw [four,add_assoc]
  exact ⟨monic_X_pow_add (degree_le_natDegree.trans_lt (by exact_mod_cast he)),
    by rw [natDegree_add_eq_left_of_natDegree_lt
      (by rw [natDegree_X_pow];exact he),natDegree_X_pow]⟩

lemma above (p : 𝕜[X]) (h : q.Monic) (hh : q.natDegree = n) (hn : 0 < n)
    (i : ℕ) (hi : n ≤ i) : p.coeff i = (q*(p /ₘ q)).coeff i := by
  have he := natDegree_modByMonic_lt p h (by intro hq;rw [hq,natDegree_one] at hh;omega)
  have hz := coeff_eq_zero_of_natDegree_lt ((he.trans_eq hh).trans_le hi)
  rwa [modByMonic_eq_sub_mul_div,coeff_sub,sub_eq_zero] at hz

lemma recurrence (p : 𝕜[X]) (i : ℕ) :
    (p /ₘ d.four).coeff i = p.coeff (i+4) -
      d.a*(p /ₘ d.four).coeff (i+2) - d.b*(p /ₘ d.four).coeff (i+3) := by
  rw [above p d.four_top.1 d.four_top.2 (by decide) (i+4) (by omega)]
  have eq (q : 𝕜[X]) :
      d.four*q = q*X^4+C d.a*(q*X^2)+C d.b*(q*X^1) := by unfold four;ring
  rw [eq,coeff_add,coeff_add,coeff_mul_X_pow,coeff_C_mul,coeff_C_mul,
    show i+4=i+2+2 by omega,coeff_mul_X_pow,show i+2+2=i+3+1 by omega,coeff_mul_X_pow]
  ring

lemma residue_four (p : 𝕜[X]) :
    (p %ₘ d.four).coeff 3 =
      p.coeff 3 - d.a*(p /ₘ d.four).coeff 1 - d.b*(p /ₘ d.four).coeff 2 := by
  have eq (q : 𝕜[X]) :
      d.four*q = q*X^4+C d.a*(q*X^2)+C d.b*(q*X^1) := by unfold four;ring
  rw [modByMonic_eq_sub_mul_div,eq]
  simp only [coeff_sub,coeff_add,coeff_mul_X_pow',coeff_C_mul]
  norm_num
  ring

end Input

end
end MultiplicationBudget.AQuadric

module

public import PairRows.BaseRows
public import Mathlib.Topology.Instances.Matrix

/-! A degree-ordered basis with the fifteenth coefficient missing, valid also at zero residue. -/
@[expose] public section
namespace MultiplicationBudget.ABCCommon
open Polynomial
noncomputable section

abbrev Full := Fin 16 → ℝ

def col (p : Base) : Fin 16 → ℝ[X] :=
  ![1,X,X^2,X^3,X^4,L p*X,L p*X^2,X^7,H p,H p*X,H p*X^2,H p*X^3,
    T p,T p*X,T p*X^2,H p^2]

def exponent (i : Fin 16) := if i.val = 15 then 16 else i.val

theorem exponent_strict : StrictMono exponent := by
  intro i j h
  unfold exponent
  split <;> split <;> omega

def Leading (Y : ℝ[X]) (n : ℕ) := Y.Monic ∧ Y.natDegree = n

lemma Leading.shift {Y : ℝ[X]} {n : ℕ} (h : Leading Y n) (k : ℕ) :
    Leading (Y*X^k) (n+k) :=
  ⟨h.1.mul (monic_X_pow k), by rw [h.1.natDegree_mul (monic_X_pow k),h.2,natDegree_X_pow]⟩

lemma Leading.next {Y : ℝ[X]} {n : ℕ} (h : Leading Y n) : Leading (Y*X) (n+1) := by
  simpa only [pow_one] using h.shift 1

theorem col_top (p : Base) (i : Fin 16) : Leading (col p i) (exponent i) := by
  have l : Leading (L p) 4 := L_top p
  have h : Leading (H p) 8 := ⟨H_monic p,H_degree p⟩
  have t : Leading (T p) 12 := T_top p
  have x (k : ℕ) : Leading (X^k) k := ⟨monic_X_pow _,natDegree_X_pow _⟩
  fin_cases i
  · exact ⟨monic_one,natDegree_one⟩
  · exact ⟨monic_X,natDegree_X⟩
  · exact x 2
  · exact x 3
  · exact x 4
  · exact l.next
  · exact l.shift 2
  · exact x 7
  · exact h
  · exact h.next
  · exact h.shift 2
  · exact h.shift 3
  · exact t
  · exact t.next
  · exact t.shift 2
  exact show Leading (H p^2) 16 from ⟨h.1.pow _,by rw [natDegree_pow,h.2]⟩

lemma col_missing (p : Base) (i : Fin 16) : (col p i).coeff 15 = 0 := by
  by_cases h : i.val = 15
  · have hi : i = 15 := by omega
    subst i
    change (H p^2).coeff 15 = 0
    have hz := (H_monic p).nextCoeff_pow 2
    rw [nextCoeff_of_natDegree_pos (by rw [natDegree_pow,H_degree];decide :
      0 < (H p^2).natDegree),natDegree_pow,H_degree,
      nextCoeff_of_natDegree_pos (by rw [H_degree];decide : 0 < (H p).natDegree),
      H_degree,H_seventh,smul_zero] at hz
    exact hz
  apply coeff_eq_zero_of_natDegree_lt
  rw [(col_top p i).2,exponent,ite_eq_right h]
  omega

end
end MultiplicationBudget.ABCCommon

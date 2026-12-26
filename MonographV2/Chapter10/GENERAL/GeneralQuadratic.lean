import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic

/-! Algebraic coefficient computations in the original GENERAL §6 flag. -/
namespace MF01.General
open Polynomial
noncomputable section
abbrev P := Polynomial ℝ

def highCoord (d : ℕ) (M : P) (j : ℕ) (W : P) : ℝ := W.coeff j - W.coeff (2*d) * M.coeff j

def vector (N Z : P) (a b c : ℝ) : P := C a*N + C b*X^2 + C c*X + Z

lemma square_split (N Z : P) (a b c : ℝ) :
  vector N Z a b c ^ 2 = C (a^2)*N^2 + C (2*a*b)*(N*X^2) + C (2*a*c)*(N*X) + C (2*a)*(N*Z) + (C b*X^2+C c*X+Z)^2 := by
  unfold vector
  simp only [map_mul, map_pow, map_ofNat]
  ring

lemma lower_degree (d : ℕ) (hd : 4 ≤ d) (Z : P) (hZ : Z.natDegree ≤ d/2) (b c : ℝ) :
  (C b*X^2+C c*X+Z).natDegree ≤ d/2 := by
  apply (natDegree_add_le _ _).trans
  refine max_le ?_ hZ
  apply (natDegree_add_le _ _).trans
  refine max_le ?_ ?_
  · exact (natDegree_mul_le.trans (by simp; omega))
  · exact (natDegree_mul_le.trans (by simp; omega))

lemma lower_sq_coeff (d : ℕ) (hd : 4 ≤ d) (Z : P) (hZ : Z.natDegree ≤ d/2) (b c : ℝ) {j : ℕ} (hj : d < j) :
  ((C b*X^2+C c*X+Z)^2).coeff j = 0 := by
  apply coeff_eq_zero_of_natDegree_lt
  have h := lower_degree d hd Z hZ b c
  exact (natDegree_pow_le.trans_lt (by omega))

lemma coeff_N_sq_top (N : P) (d : ℕ) (hN : N.Monic) (hNd : N.natDegree = d) :
  (N^2).coeff (2*d)=1 := by
  have hdeg : (N^2).natDegree = 2*d := by rw [natDegree_pow, hNd]
  rw [← hdeg, (hN.pow 2).coeff_natDegree]

lemma vector_sq_top (N Z : P) (d : ℕ) (hd : 4 ≤ d) (hN : N.Monic) (hNd : N.natDegree = d)
    (hZ : Z.natDegree ≤ d/2) (a b c : ℝ) : (vector N Z a b c ^2).coeff (2*d)=a^2 := by
  have hz1 : (N*X^2).coeff (2*d)=0 := coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt (by simp [hNd]; omega))
  have hz2 : (N*X).coeff (2*d)=0 := coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt (by simp [hNd]; omega))
  have hz3 : (N*Z).coeff (2*d)=0 := coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt (by omega))
  rw [square_split]
  simp only [coeff_add, coeff_C_mul, coeff_N_sq_top N d hN hNd, hz1,hz2,hz3,lower_sq_coeff d hd Z hZ b c (by omega : d<2*d),mul_one,mul_zero,add_zero]

/-- GENERAL property 1: for all lower coordinates fixed, the first equation
has coefficient 2a in b, and the second equation successively has coefficient 2a in c. -/
theorem high_triangular (N M Z : P) (d : ℕ) (hd : 4 ≤ d) (hN : N.Monic) (hNd : N.natDegree = d)
    (hZ : Z.natDegree ≤ d/2) (a b c : ℝ) :
    let W := vector N Z a b c ^2
    highCoord d M (d+2) W = 2*a*b + a^2*((N^2).coeff (d+2)-M.coeff (d+2)) + 2*a*(N*Z).coeff (d+2) ∧
    highCoord d M (d+1) W = 2*a*c + 2*a*b*N.coeff (d-1) + a^2*((N^2).coeff (d+1)-M.coeff (d+1)) + 2*a*(N*Z).coeff (d+1) := by
  have hcN : N.coeff d = 1 := by rw [← hNd,hN.coeff_natDegree]
  have h1 : (N*X^2).coeff (d+2)=1 := by rw [coeff_mul_X_pow,hcN]
  have h2 : (N*X).coeff (d+2)=0 := coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt (by simp [hNd]))
  have h3 : (N*X).coeff (d+1)=1 := by rw [← pow_one X, coeff_mul_X_pow,hcN]
  have h4 : (N*X^2).coeff (d+1)=N.coeff (d-1) := by
    rw [show d+1=(d-1)+2 by omega,coeff_mul_X_pow]
  dsimp only
  unfold highCoord
  rw [vector_sq_top N Z d hd hN hNd hZ a b c]
  rw [square_split]
  simp only [coeff_add, coeff_C_mul,h1,h2,h3,h4,lower_sq_coeff d hd Z hZ b c (by omega : d<d+2),lower_sq_coeff d hd Z hZ b c (by omega : d<d+1)]
  constructor <;> ring

/-- Two simultaneous zero equations determine b,c uniquely when the top a is nonzero. -/
theorem high_zero_unique (N M Z : P) (d : ℕ) (hd : 4 ≤ d) (hN : N.Monic) (hNd : N.natDegree = d)
    (hZ : Z.natDegree ≤ d/2) {a b c b' c' : ℝ} (ha : a ≠ 0)
    (h : highCoord d M (d+2) (vector N Z a b c ^2)=0 ∧ highCoord d M (d+1) (vector N Z a b c ^2)=0)
    (h' : highCoord d M (d+2) (vector N Z a b' c' ^2)=0 ∧ highCoord d M (d+1) (vector N Z a b' c' ^2)=0) : b=b' ∧ c=c' := by
  obtain ⟨r,s⟩ := high_triangular N M Z d hd hN hNd hZ a b c
  obtain ⟨r',s'⟩ := high_triangular N M Z d hd hN hNd hZ a b' c'
  rw [h.1] at r; rw [h'.1] at r'
  have hb : b=b' := by
    have hh : a*(b-b')=0 := by linarith [r,r']
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left ha)
  subst b'
  rw [h.2] at s; rw [h'.2] at s'
  have hc : c=c' := by
    have hh : a*(c-c')=0 := by linarith [s,s']
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left ha)
  exact ⟨rfl,hc⟩

end
end MF01.General

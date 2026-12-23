module

public import StructureCompetition.IsolatedGaps.Combined

/-! Sparse integer coefficient lists and real linear functionals for the promotion witnesses. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
noncomputable section

abbrev Terms := List (ℕ × ℤ)

def realizeTerms : Terms → ℝ[X]
  | [] => 0
  | (n,a)::l => C (a:ℝ)*X^n + realizeTerms l

def termsShift (n : ℕ) (c : ℤ) (l : Terms) :=
  l.map fun p => (n+p.1,c*p.2)

def termsProduct : Terms → Terms → Terms
  | [],_ => []
  | (n,a)::l,r => termsShift n a r ++ termsProduct l r

lemma terms_append (l r : Terms) : realizeTerms (l++r) = realizeTerms l + realizeTerms r := by
  induction l with
  | nil => simp [realizeTerms]
  | cons p l ih =>
    obtain ⟨n,a⟩ := p
    rw [List.cons_append,realizeTerms,realizeTerms,ih,add_assoc]

lemma shift_real (n : ℕ) (c : ℤ) (l : Terms) :
    realizeTerms (termsShift n c l) = C (c:ℝ)*X^n * realizeTerms l := by
  induction l with
  | nil => simp [termsShift,realizeTerms]
  | cons p l ih =>
    obtain ⟨m,a⟩ := p
    rw [show termsShift n c ((m,a)::l) = (n+m,c*a)::termsShift n c l by rfl,
      realizeTerms,realizeTerms,ih,Int.cast_mul,map_mul,pow_add]
    ring

lemma product_real (l r : Terms) :
    realizeTerms (termsProduct l r) = realizeTerms l * realizeTerms r := by
  induction l with
  | nil => simp [termsProduct,realizeTerms]
  | cons p l ih =>
    obtain ⟨n,a⟩ := p
    rw [termsProduct,terms_append,shift_real,ih,realizeTerms,add_mul]

def weightAt (row : List ℤ) (i : ℕ) : ℤ := row[i]?.getD 0

def testTerms (row : List ℤ) : Terms → ℤ
  | [] => 0
  | (n,a)::l => a*weightAt row n + testTerms row l

def lookup (row : List ℤ) : ℝ[X] →ₗ[ℝ] ℝ :=
  Polynomial.lsum (fun i => (weightAt row i : ℝ) • LinearMap.id)

lemma lookup_single (row : List ℤ) (c : ℝ) (n : ℕ) :
    lookup row (C c*X^n) = c*(weightAt row n:ℝ) := by
  rw [lookup,C_mul_X_pow_eq_monomial,lsum_apply,sum_monomial_index]
  · simp [mul_comm]
  simp

theorem lookup_real (row : List ℤ) (l : Terms) :
    lookup row (realizeTerms l) = (testTerms row l:ℝ) := by
  induction l with
  | nil => simp [realizeTerms,testTerms]
  | cons p l ih =>
    obtain ⟨n,a⟩ := p
    rw [realizeTerms,map_add,lookup_single,ih,testTerms,Int.cast_add,Int.cast_mul]

theorem lookup_multiple {row : List ℤ} {D : Terms} {p : ℝ[X]} {n : ℕ}
    (h : ∀ i : Fin (n+1), testTerms row (termsShift i 1 D) = 0)
    (hp : p.natDegree ≤ n) : lookup row (p*realizeTerms D) = 0 := by
  rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp),Finset.sum_mul,map_sum]
  apply Finset.sum_eq_zero
  intro i hi
  have hu := lookup_real row (termsShift i 1 D)
  rw [h ⟨i,Finset.mem_range.mp hi⟩,shift_real,Int.cast_one,C_1,one_mul,Int.cast_zero] at hu
  rw [mul_assoc,← smul_eq_C_mul,map_smul,hu,smul_zero]

end

end StructureCompetition.IsolatedGaps

module

public import StructureCompetition.Physical45.PackedSlots

/-! Bounds on the support prevent carry between layers. All convolution sums are over actual polynomial coefficients. -/
@[expose] public section
namespace StructureCompetition.Physical45.Radial
open Set Filter Topology Transition45
noncomputable section

open Polynomial Marks45
open scoped Polynomial

def degreeAt (n : ℕ) := 4*(n%12) + n/12

lemma absent_term (z : Marks45.Chart) (a : Marks45.Term) {n : ℕ}
    (h : a.weight < degreeAt n) :
    (a.apply X (X^12) 0 z).coeff n = 0 := by
  have ne : n ≠ a.i + 12*a.j := by
    unfold Marks45.Term.weight at h
    unfold degreeAt at h
    omega
  rw [Marks45.Term.apply,← pow_mul,← pow_add,coeff_C_mul,coeff_X_pow,ite_eq_right ne,mul_zero]

lemma absent (z : Marks45.Chart) (p : Formula) {n : ℕ}
    (h : p.limit < degreeAt n) :
    (p.apply X (X^12) 0 z).coeff n = 0 := by
  rw [← Formula.expanded,sumTerms]
  have bound := p.bound
  generalize p.terms = l at bound ⊢
  induction l with
  | nil => simp
  | cons a l ih =>
    have he := bound a (List.mem_cons_self ..)
    rw [List.map_cons,List.sum_cons,coeff_add,absent_term z a (he.trans_lt h),
      zero_add,ih (fun b hb => bound b (List.mem_cons_of_mem _ hb))]

def hi (z : Marks45.Chart) (i : ℕ) := (F X (X^12) z).coeff i
def lo (z : Marks45.Chart) (i : ℕ) := (G X (X^12) z).coeff i
def trim (b : ℕ) (p : ℕ → ℝ) (i : ℕ) := if degreeAt i ≤ b then p i else 0

lemma hi_eq (z : Marks45.Chart) (i : ℕ) :
    (F X (X^12) z).coeff i = trim 24 (hi z) i := by
  unfold trim
  split
  · rfl
  next h =>
    rw [← upperForm_eq X (X^12) 0 z]
    exact absent z _ (upper_limit.trans_lt (not_le.mp h))

lemma lo_eq (z : Marks45.Chart) (i : ℕ) :
    (G X (X^12) z).coeff i = trim 20 (lo z) i := by
  unfold trim
  split
  · rfl
  next h =>
    rw [← lowerForm_eq X (X^12) 0 z]
    exact absent z _ (lower_limit.trans_lt (not_le.mp h))

def convolution (f g : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range (n+1), trim 24 f i * trim 20 g (n-i)

lemma prod_layer (z : Marks45.Chart) (n : ℕ) :
    (F X (X^12) z * G X (X^12) z).coeff n = convolution (hi z) (lo z) n := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (f := fun i j =>
    (F X (X^12) z).coeff i * (G X (X^12) z).coeff j)]
  unfold convolution
  exact Finset.sum_congr rfl fun i _ => by rw [hi_eq,lo_eq]

end
end StructureCompetition.Physical45.Radial

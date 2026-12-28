module
public import RollingFourier.Terminal

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset MeasureTheory WeightedSinc OriginalOuter
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A]

/-- Prefix and its retained sublist use the same index set. Equal values
in distinct positions are allowed; the resulting atom is exactly the
empirical frequency, not uniform on the distinct value support. -/
def retainedWeight (S : Finset A) (i : A) : ℝ :=
  if i ∈ S then 1/(S.card:ℝ) else 0

def prefixWeight (_ : A) : ℝ := 1/(Fintype.card A:ℝ)

omit [Fintype A] in
lemma retained_nonneg (S : Finset A) (i : A) :
    0 ≤ retainedWeight S i := by unfold retainedWeight; split <;> positivity

omit [DecidableEq A] in
lemma prefix_nonneg (i : A) : 0 ≤ prefixWeight i := by unfold prefixWeight; positivity

lemma retained_total (S : Finset A) (hp : 0 < S.card) :
    ∑ i : A, retainedWeight S i = 1 := by
  classical
  unfold retainedWeight
  rw [← Finset.sum_filter]
  rw [show univ.filter (fun i => i ∈ S) = S from by ext i; simp]
  rw [Finset.sum_const, nsmul_eq_mul]
  have h : (S.card:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp

omit [DecidableEq A] in
lemma prefix_total (hp : 0 < Fintype.card A) :
    ∑ i : A, prefixWeight i = 1 := by
  unfold prefixWeight
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have h : (Fintype.card A:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp

lemma retained_pointwise (S : Finset A) (hp : 0 < S.card) (i : A) :
    retainedWeight S i ≤ ((Fintype.card A:ℝ)/S.card)*prefixWeight i := by
  have hA : 0 < Fintype.card A := hp.trans_le (card_le_univ S)
  have hA' : (Fintype.card A:ℝ) ≠ 0 := by exact_mod_cast hA.ne'
  have hS' : (S.card:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  unfold retainedWeight prefixWeight
  split
  · apply le_of_eq
    field_simp
  · positivity

/-- Exact retained/proposal prefix comparison, with W accepted positions
and Z rejected positions (T=W+Z). The price is (1+Z/W)^(2q), even for
repeated proposal values. This proves the actual first comparison of §5. -/
theorem retained_integral (S : Finset A) (hp : 0 < S.card) (Z : ℕ)
    (hT : Fintype.card A = S.card + Z)
    (x : A → ℤ) (q : ℕ) (v : B → ℝ) (y : B → ℤ) (r : ℕ)
    (hv : ∀ b, 0 ≤ v b) :
    (∫ t in Set.Icc (0:ℝ) 1, ‖fourier (retainedWeight S) x t‖^(2*q)*‖fourier v y t‖^(2*r)) ≤
      (1+(Z:ℝ)/S.card)^(2*q) *
      (∫ t in Set.Icc (0:ℝ) 1, ‖fourier (prefixWeight : A → ℝ) x t‖^(2*q)*‖fourier v y t‖^(2*r)) := by
  have hC : (Fintype.card A:ℝ)/S.card = 1+(Z:ℝ)/S.card := by
    rw [hT,Nat.cast_add,add_div]
    have h : (S.card:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
    rw [div_self h]
  rw [← hC]
  exact integral_domination (retainedWeight S) prefixWeight x q v y r _
    (retained_nonneg S) prefix_nonneg hv (by positivity) (retained_pointwise S hp)

end
end MultiplicationBudget.RollingFourier

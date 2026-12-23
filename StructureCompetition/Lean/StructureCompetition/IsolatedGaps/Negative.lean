module

public import StructureCompetition.IsolatedGaps.Density

/-! A homogeneous sign test for the second drop, including points on the top-degree hyperplane. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
noncomputable section

variable {n : ℕ} {Y : ℝ[X]}

lemma translate_second (h : Y.natDegree ≤ n) (hn : 2 ≤ n) (b : ℝ) :
    (taylor b Y).coeff (n-2) = Y.coeff (n-2) +
      ((n:ℝ)-1)*Y.coeff (n-1)*b + ((n:ℝ)*(n-1:ℝ)/2)*Y.coeff n*b^2 := by
  have h₁ : (1+(n-2)).choose (n-2) = n-1 := by
    rw [Nat.add_comm,Nat.choose_succ_self_right]
    omega
  rw [show 1+(n-2) = n-1 by omega] at h₁
  rw [translated_row h,show n-(n-2) = 2 by omega]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.choose_self,
    Nat.cast_one,one_mul,pow_zero,mul_one,pow_one,h₁,show 2+(n-2) = n by omega,
    show 1+(n-2) = n-1 by omega,Nat.choose_symm hn,Nat.cast_choose_two,
    Nat.cast_sub (by omega : 1 ≤ n)]

def negativeTest (n : ℕ) (Y : ℝ[X]) :=
  2*(n:ℝ)*Y.coeff n*Y.coeff (n-2) < (n-1:ℝ)*(Y.coeff (n-1))^2

lemma center_sign (h : Y.natDegree = n) (hn : 2 ≤ n) :
    2*(n:ℝ)*(Y.coeff n)^2 * (centered n Y).coeff (n-2) =
      2*(n:ℝ)*Y.coeff n*Y.coeff (n-2) - (n-1:ℝ)*(Y.coeff (n-1))^2 := by
  have hp : 0 < n := by omega
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have ht := nonzero_lead h hp
  rw [centered,coeff_C_mul,translate_second h.le hn,offset]
  field_simp
  ring

lemma negative_center (h : Y.natDegree = n) (hn : 2 ≤ n) (ht : negativeTest n Y) :
    (centered n Y).coeff (n-2) < 0 := by
  have h₁ := center_sign h hn
  have h₂ : 0 ≤ 2*(n:ℝ)*(Y.coeff n)^2 := by positivity
  apply lt_of_not_ge
  intro he
  exact (sub_neg.mpr ht).not_ge (h₁ ▸ mul_nonneg h₂ he)

theorem negative_full {l : Level} (hd : Y.natDegree = l.degree) (ht : negativeTest l.degree Y)
    (c : ℝ) : Full l c Y := by
  by_cases hb : betaRow l.degree Y = 0
  · exact zero_full hd hb c
  rw [full_iff hd hb]
  apply Covered.exact
  apply Next.covered
  have hh := l.degree_pos
  have he := canonical_head hd hb
  refine Or.inr ⟨_,_,he,?_⟩
  rw [canonical,dilate_row _ (root3_ne hb) _ (by omega)]
  exact div_neg_of_neg_of_pos (negative_center hd (by omega) ht)
    (sq_pos_of_ne_zero (root3_ne hb))

end

end StructureCompetition.IsolatedGaps

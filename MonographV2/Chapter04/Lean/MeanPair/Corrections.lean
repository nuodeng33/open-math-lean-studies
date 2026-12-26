module

public import MeanPair.Tests

/-! MEAN-PAIR. Centered parametrizations and the three single-coordinate corrections. -/
@[expose] public section
namespace MultiplicationBudget.MeanPair
open Polynomial
noncomputable section

variable {m n k i : ℕ} {M D S T L A U V p q : ℝ[X]}

lemma first_center (hm : Centered 16 M) (hd : Centered 12 D)
    (hr : resR M D = 0) :
    ∃ A r : ℝ[X], Centered 4 A ∧ r.natDegree ≤ 10 ∧ M = D*A+r := by
  have hs := div_center hm hd (by decide)
  have he := reduce_row (div_four hm.toTop hd.toTop (by decide)).2 hr
  exact ⟨_,_,hs,he,by rw [add_sub_cancel]⟩

lemma second_center (hm : Centered 16 M) (hd : Centered 12 D)
    (h : resB M = 0 ∧ resC M D = 0) :
    ∃ S L P Q : ℝ[X], Centered 8 S ∧ Centered 4 L ∧
      P.natDegree ≤ 6 ∧ Q.natDegree ≤ 6 ∧ M = S^2 + P ∧ D = S*L + Q := by
  have hs := octic_center hm
  have hl := div_center hd hs (by decide)
  have he := reduce_row (octic_spec hm.toTop).2 (show (M-octic M^2).coeff 7 = 0 by
    have hb := h.1;unfold resB at hb;linarith)
  have hg := reduce_row (div_four hd.toTop hs.toTop (by decide)).2 h.2
  exact ⟨_,_,_,_,hs,hl,he,hg,by rw [add_sub_cancel],by rw [add_sub_cancel]⟩

def correct (p : ℝ[X]) (i : ℕ) (a : ℝ) := p-C a*X^i

lemma correct_center (h : Centered n p) (hi : i < n-1) (a : ℝ) :
    Centered n (correct p i a) := by
  rw [correct,sub_eq_add_neg]
  apply h.plus
  rw [natDegree_neg]
  exact (natDegree_C_mul_le ..).trans_lt ((natDegree_X_pow _).trans_lt hi)

lemma correct_cap (h : (p-q).natDegree ≤ n+1) {a : ℝ}
    (ha : a = (p-q).coeff (n+1)) :
    (correct p (n+1) a-q).natDegree ≤ n := by
  rw [correct,sub_right_comm]
  apply reduce_row ((natDegree_sub_le ..).trans
    (max_le h ((natDegree_C_mul_le ..).trans (natDegree_X_pow _).le)))
  rw [coeff_sub,coeff_C_mul,coeff_X_pow,ite_eq_left rfl,mul_one,ha,sub_self]

lemma correct_first (hm : Top 16 M) (hd : Top 12 D) :
    firstLocus (correct M 11 (resR M D)) D := by
  obtain ⟨ha,he⟩ := div_four hm hd (by decide)
  exact ⟨_,ha.cap,correct_cap he rfl⟩

lemma correct_second (hm : Top 16 M) (hd : Top 12 D) :
    secondLocus (correct M 7 (2*resB M)) (correct D 7 (resC M D)) := by
  obtain ⟨hs,he⟩ := octic_spec hm
  obtain ⟨hl,hq⟩ := div_four hd hs (by decide)
  exact ⟨_,_,hs.monic,hs.degree,hl.monic,hl.degree,
    correct_cap he (by unfold resB;ring),correct_cap hq rfl⟩

end
end MultiplicationBudget.MeanPair

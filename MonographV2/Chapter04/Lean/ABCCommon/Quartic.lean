module

public import ABCCommon.Quadratic

/-! When the second product reaches four, its degree-four line determines the whole register. -/
@[expose] public section
namespace MultiplicationBudget.ABCCommon
open Polynomial
noncomputable section

variable {P Q D F G M N H T f g p q x y w : ℝ[X]} {n m j k : ℕ} {V W : Space ℝ}
  {a b c d e : ℝ}

theorem curved_top (b : ℝ) : (curved b).Monic ∧ (curved b).natDegree = 4 := by
  have hd : (C b * X^3 : ℝ[X]).natDegree < 4 := by compute_degree!
  refine ⟨monic_X_pow_add (degree_le_natDegree.trans_lt (by exact_mod_cast hd)),?_⟩
  rw [curved,natDegree_add_eq_left_of_natDegree_lt
    (by rw [natDegree_X_pow]; exact hd),natDegree_X_pow]

theorem curved_prev (b : ℝ) : (curved b).nextCoeff = b := by
  rw [nextCoeff_of_natDegree_pos (by rw [(curved_top b).2];decide),(curved_top b).2]
  norm_num [curved,coeff_X_pow]

lemma E₂_after (run : Grow 2 V) (hp : p ∈ V) (hd : p.natDegree = 4) :
    ∃ b, V = E₂ b := by
  cases run with
  | @step _ W f g before hf hg =>
    have hi : Cap W 2 := before.cap
    have step := (full_deg hi hp (by omega)).trans hd
    have eq := deg_product (show 0 < (f*g).natDegree by omega)
    have := hi _ hf
    have := hi _ hg
    have ew := two_complete before hf (by omega)
    obtain ⟨F,c,mF,dF,hc,ef⟩ := normalize_row (show 0 < (f*g).natDegree by omega)
    have h4 : F.coeff 4 = 1 := by
      have ht := mF.coeff_natDegree
      rwa [dF,step] at ht
    let b := F.coeff 3
    have h : F-curved b ∈ E₁ := by
      apply quadratic_mem
      rw [natDegree_le_iff_coeff_eq_zero]
      intro i hi
      by_cases hv : i ≤ 4
      · interval_cases i <;> norm_num [curved,b,coeff_X_pow,h4]
      rw [coeff_sub,coeff_eq_zero_of_natDegree_lt (show F.natDegree < i by omega),
        coeff_eq_zero_of_natDegree_lt ((curved_top b).2.trans_lt (by omega : 4 < i)),sub_zero]
    exact ⟨b,by rw [ew,ef,scaleRow hc,sameRow h];rfl⟩

lemma E₂_cap (b : ℝ) : Cap (E₂ b) 4 :=
  cap_one.add (n := 4) (curved_top b).2.le

lemma E₂_degree (hp : p ∈ E₂ b) : p.natDegree ≤ 2 ∨ p.natDegree = 4 := by
  rcases le_or_gt p.natDegree 2 with h|h
  · exact .inl h
  exact .inr ((full_deg cap_one hp h).symm.trans (curved_top b).2)

lemma E₂_prev (hp : p ∈ E₂ b) (hm : p.Monic) (hd : p.natDegree = 4) :
    p.nextCoeff = b :=
  (high_prev cap_one hp (by omega) hm (curved_top b).1).trans (curved_prev b)

end
end MultiplicationBudget.ABCCommon

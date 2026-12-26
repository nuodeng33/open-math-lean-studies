module

public import AHistory.Thin

/-! Quadratic terms in two old quartics have dependent seventh and eighth coefficients. -/
@[expose] public section
namespace MultiplicationBudget.ABCCommon
open Polynomial
noncomputable section

variable {P Q D F G M N H T f g p q x y w : ℝ[X]} {n m j k : ℕ} {V W : Space ℝ}
  {a b c d e : ℝ}

lemma pow_curved (b : ℝ) : curved b ^ 2 ∈ thin b := by
  apply thin_iff.mpr
  have eq : curved b ^ 2 = X^8+C (2*b)*X^7+C (b^2)*X^6 := by
    simp only [curved,map_mul,map_ofNat,map_pow]
    ring
  rw [eq]
  refine ⟨by compute_degree!,?_⟩
  simp only [coeff_add,coeff_C_mul,coeff_X_pow]
  norm_num

lemma prod_quadratic (hx : x ∈ E₁) (hy : y ∈ E₂ b) : x*y ∈ thin b :=
  six_thin _ (natDegree_mul_le.trans (Nat.add_le_add (cap_one _ hx) (E₂_cap _ _ hy)))

lemma thin_mul (hx : x ∈ E₂ b) (hy : y ∈ E₂ b) : x*y ∈ thin b := by
  obtain ⟨v,hv,c,rfl⟩ := splitRow hx
  rw [add_mul,smul_mul_assoc]
  refine (thin b).add_mem (prod_quadratic hv hy) ((thin b).smul_mem _ ?_)
  obtain ⟨w,hw,d,rfl⟩ := splitRow hy
  rw [mul_add,mul_comm _ w,mul_smul_comm,← sq]
  exact (thin b).add_mem (prod_quadratic hw (newRow E₁ _))
    ((thin b).smul_mem _ (pow_curved b))

lemma quad_early (b : ℝ) (hp : p.natDegree ≤ 2) : p ∈ E₂ b :=
  oldRow (quadratic_mem hp)

lemma E₂_constant (b a : ℝ) : C a ∈ E₂ b := quad_early _ (by simp)

lemma E₂_diff (hf : f ∈ E₂ b) (hg : g ∈ E₂ b)
    (mf : f.Monic) (mg : g.Monic) (df : f.natDegree = 4) (dg : g.natDegree = 4) :
    (f-g).natDegree ≤ 2 := by
  have h := high_rep cap_one hf (by omega) mf (curved_top b).1
  have k := high_rep cap_one hg (by omega) mg (curved_top b).1
  exact cap_one _ (by simpa using E₁.sub_mem h k : f-g ∈ E₁)

lemma Tower.octic_rest (t : Tower V b H) (hf : f ∈ V)
    (mf : f.Monic) (df : f.natDegree = 8) : f-H ∈ E₂ b := by
  rw [t.eq] at hf
  exact high_rep (E₂_cap _) hf (by omega) mf t.monic

end
end MultiplicationBudget.ABCCommon

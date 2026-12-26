module

public import ABCCommon.Early
public import MatrixCertificates.MultiplicationOcticSection

/-! The real octic section works for every centered monic octic, modulo the four early rows. -/
@[expose] public section
namespace MultiplicationBudget.ABCCommon
open Polynomial
noncomputable section

variable {P Q D F G M N H T f g p q x y w : ℝ[X]} {n m j k : ℕ} {V W : Space ℝ}
  {a b c d e : ℝ}

lemma low_rows (hp : p.natDegree ≤ 8) (h8 : p.coeff 8 = 0) (h7 : p.coeff 7 = 0)
    (h6 : p.coeff 6 = 0) (h5 : p.coeff 5 = 0) (h3 : p.coeff 3 = 0) : p ∈ E := by
  apply mem_E _ h3
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  by_cases h : j ≤ 8
  · interval_cases j <;> assumption
  exact coeff_eq_zero_of_natDegree_lt (by omega)

lemma top_eight (hm : H.Monic) (hd : H.natDegree = 8) : H.coeff 8 = 1 :=
  hd ▸ hm.coeff_natDegree

lemma three_reduced (u v w : ℝ) :
    Grow 3 (addRow E (X^8+C u*X^6+C v*X^5+C w*X^3)) := by
  obtain ⟨a,b,c,d,s,t,eq⟩ := Classify32.octic_section 0 u v w
  simp only [HighStrip.H,HighStrip.G,map_zero,zero_mul,add_zero,
    show ((X:ℝ[X])^4)^2 = X^8 by ring] at eq
  have h₁ := E.add_mem (E.add_mem x4E (cMul a xE)) (cMul b x2E)
  have h₂ := E.add_mem (E.add_mem x4E (cMul c xE)) (cMul d x2E)
  have he : (X^4+C a*X+C b*X^2)*(X^4+C c*X+C d*X^2) -
      (X^8+C u*X^6+C v*X^5+C w*X^3) ∈ E := by
    rw [eq,add_assoc _ (C s*X^4),add_sub_cancel_left]
    exact E.add_mem (cMul _ x4E) (cMul _ x2E)
  rw [←sameRow he]
  exact grow_E.step h₁ h₂

theorem three (hm : H.Monic) (hd : H.natDegree=8) (hz : H.coeff 7=0) :
    Grow 3 (addRow E H) := by
  let p := X^8+C (H.coeff 6)*X^6+C (H.coeff 5)*X^5+C (H.coeff 3)*X^3
  have hp : p.natDegree ≤ 8 := by unfold p;compute_degree!
  have h : H-p ∈ E := by
    apply low_rows ((natDegree_sub_le ..).trans (max_le hd.le hp))
    all_goals norm_num [p,coeff_X_pow,hz,top_eight hm hd]
  rw [sameRow h]
  exact three_reduced _ _ _

end
end MultiplicationBudget.ABCCommon

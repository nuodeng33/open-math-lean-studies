module

public import PairCReal.Reflected

/-! PAIR-CHARTS. The visible entries of the octic and the twelfth pivot without any residue assumptions. -/
@[expose] public section
namespace MultiplicationBudget.PairCReal
open Filter Topology Set ABCCommon Polynomial PairC PairPrefix
noncomputable section

variable {p : Base} {a : Aux} {N : Six} {x u v : Four} {y : Data}
  {f g P D : ℝ[X]} {b c d e h j : ℝ}

lemma old_agrees (hg : D-H p ∈ E) :
    D.coeff 6 = (H p).coeff 6 ∧ D.coeff 5 = (H p).coeff 5 ∧ D.coeff 3 = (H p).coeff 3 := by
  have hc : (D-H p).natDegree ≤ 4 := grow_E.cap _ hg
  have h₆ := coeff_eq_zero_of_natDegree_lt (hc.trans_lt (by decide : 4 < 6))
  have h₅ := coeff_eq_zero_of_natDegree_lt (hc.trans_lt (by decide : 4 < 5))
  have h₃ := E_cubic hg
  simp only [coeff_sub, sub_eq_zero] at h₆ h₅ h₃
  exact ⟨h₆,h₅,h₃⟩

lemma old_data (hg : D-H p ∈ E) :
    p = data D (p 0) (p 1) (p 5) (p 6) (p 7) := by
  obtain ⟨h₆,h₅,h₃⟩ := old_agrees hg
  simp only [H_expansion,octTail,coeff_add,coeff_C_mul,coeff_X_pow] at h₆ h₅ h₃
  norm_num at h₆ h₅ h₃
  ext i
  fin_cases i <;> simp [data,residue,h₆,h₅,h₃]
  ring

lemma shift_quart (p : Base) :
    H p*L p = H p*X^4 + C (p 0)*(H p*X^2) + C (p 1)*(H p*X) := by
  simp only [L,quart]
  ring

lemma pivot_drops (hg : D-H p ∈ E) :
    (T p).coeff 10 = D.coeff 6 + p 0 ∧
    (T p).coeff 9 = D.coeff 5 + p 1 ∧
    (T p).coeff 7 = D.coeff 3 + p 0*D.coeff 5 + p 1*D.coeff 6 := by
  obtain ⟨h₆,h₅,h₃⟩ := old_agrees hg
  have hcap := omega_cap p
  have ht := (H_head p).top
  rw [T,shift_quart,h₆,h₅,h₃]
  norm_num [coeff_mul_X_pow',coeff_mul_X,coeff_eq_zero_of_natDegree_lt
    (hcap.trans_lt (by decide : 6 < 10)),coeff_eq_zero_of_natDegree_lt
    (hcap.trans_lt (by decide : 6 < 9)),coeff_eq_zero_of_natDegree_lt
    (hcap.trans_lt (by decide : 6 < 7)),(H_head p).coeff_zero (by decide : 8 < 9),
    H_seventh,ht]

end
end MultiplicationBudget.PairCReal

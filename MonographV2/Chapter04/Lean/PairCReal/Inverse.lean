module

public import PairCReal.Omega

/-! PAIR-CHARTS. Inversion of all eight prefix coordinates, j and the ten visible residual rows. -/
@[expose] public section
namespace MultiplicationBudget.PairCReal
open Filter Topology Set ABCCommon Polynomial PairC PairPrefix
noncomputable section

variable {p : Base} {a : Aux} {N : Six} {x u v : Four} {y : Data}
  {f g P D : ℝ[X]} {b c d e h j : ℝ}

lemma omega_restore {a b c : ℝ} (h₁ : f.coeff 18 + 2*a = 0) (h₂ : f.coeff 17 + 2*b = 0)
    (h₃ : f.coeff 15 + 2*(a*g.coeff 13 + b*g.coeff 14 + c) = 0) :
    omegaOne f = a ∧ omegaTwo f = b ∧ omegaThree f g = c := by
  have ha : omegaOne f = a := by unfold omegaOne;linarith
  have hb : omegaTwo f = b := by unfold omegaTwo;linarith
  refine ⟨ha,hb,?_⟩
  rw [omegaThree,ha,hb]
  linarith only [h₃]

theorem restore_pivot (h : D-H p ∈ E) (he : (P-core p j).natDegree ≤ 16)
    (h₅ : (P-core p j).coeff 15 = 0) :
    HeadOK P D ∧ solveBase P D = p ∧ jo P D = j := by
  have hv := he.trans (by decide : 16 ≤ 18)
  obtain ⟨hk,hp,hj⟩ := determined h hv
  obtain ⟨_,ha,hb,_⟩ := known h hv
  obtain ⟨hh,hl,ht⟩ := pivot_same h ha hb
  obtain ⟨h₁,h₂,h₃⟩ := shift_rows hh hl ht P j
  rw [coeff_eq_zero_of_natDegree_lt (he.trans_lt (by decide : 16 < 18))] at h₁
  rw [coeff_eq_zero_of_natDegree_lt (he.trans_lt (by decide : 16 < 17))] at h₂
  rw [h₅] at h₃
  obtain ⟨ha',hb',hc'⟩ := omega_restore h₁.symm h₂.symm h₃.symm
  refine ⟨hk,?_,hj⟩
  simp only [solveBase,initial,hj,ha',hb',hc']
  exact hp.symm

lemma assigned (y : Data) : assign y.1 (y.2.1 0) (rows y.2.1 y.2.2) = y := by
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext i; fin_cases i <;> rfl

theorem Fits.unique (h : Fits y P D) : HeadOK P D ∧ recover P D = y := by
  obtain ⟨hh,hp,hj⟩ := restore_pivot h.2 h.range.1 h.range.2
  have hr := h.1
  rw [completed,←sub_sub] at hr
  refine ⟨hh,?_⟩
  rw [recover,normalizedResidual,hp,hj,restore_unique hr,assigned]

end
end MultiplicationBudget.PairCReal

module

public import PairCReal.Recovery

/-! PAIR-CHARTS. The logarithmic head condition is sufficient for the first six high rows. -/
@[expose] public section
namespace MultiplicationBudget.PairCReal
open Filter Topology Set ABCCommon Polynomial PairC PairPrefix
noncomputable section

variable {p : Base} {a : Aux} {N : Six} {x u v : Four} {y : Data}
  {f g P D : ℝ[X]} {b c d e h j : ℝ}

lemma high_cap (hp : Head 24 P) (hf : Head 24 f)
    (h₂ : P.coeff 22 = f.coeff 22) (h₃ : P.coeff 21 = f.coeff 21)
    (h₄ : P.coeff 20 = f.coeff 20) (h₅ : P.coeff 19 = f.coeff 19) :
    (P-f).natDegree ≤ 18 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [coeff_sub,sub_eq_zero]
  by_cases h : i ≤ 24
  · have hp' : P.coeff 23 = 0 := hp.center
    have hf' : f.coeff 23 = 0 := hf.center
    interval_cases i <;> simp [h₂,h₃,h₄,h₅,hp',hf',hp.top,hf.top]
  rw [hp.coeff_zero (by omega),hf.coeff_zero (by omega)]

lemma initial_cap (hp : Head 24 P) (hd : Head 8 D) (h : HeadOK P D) :
    (initial P D).natDegree ≤ 18 := by
  let z := baseZero P D
  let f := core z (jo P D)
  have ho : D-H z ∈ E := canonical_eight hd _ _ _ _ _
  obtain ⟨h₂,h₃,h₅⟩ := core_entries ho (jo P D)
  have hd₂ : quartD f D = quartD P D := h₂
  have hd₃ : quartE f D = quartE P D := h₃
  have hd₅ : drop5 f 24 / 2 - drop5 D 8 = -quartD P D * quartE P D := h₅
  unfold quartD at hd₂
  unfold quartE at hd₃
  have ha : P.coeff 22 = f.coeff 22 := by linarith only [hd₂]
  have hb : P.coeff 21 = f.coeff 21 := by linarith only [hd₃]
  apply high_cap hp (core_high z (jo P D)) ha hb
  · rw [(core_top z (jo P D)).2.2.1]
    unfold jo z
    ring
  have ht := h.trans hd₅.symm
  change P.coeff 19 = f.coeff 19
  norm_num [drop5,ha,hb] at ht
  linarith only [ht]

lemma reduce_cap {g : ℝ[X]} (h : g.natDegree ≤ 18)
    (h₁ : g.coeff 18 = 0) (h₂ : g.coeff 17 = 0) : g.natDegree ≤ 16 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  by_cases h' : i ≤ 18
  · interval_cases i <;> assumption
  exact coeff_eq_zero_of_natDegree_lt (by omega)

end
end MultiplicationBudget.PairCReal

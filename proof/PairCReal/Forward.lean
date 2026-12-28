module

public import PairCReal.Inverse

/-! PAIR-CHARTS. The head hypersurface parameterizes the ordinary chart, including h = 0. -/
@[expose] public section
namespace MultiplicationBudget.PairCReal
open Filter Topology Set ABCCommon Polynomial PairC PairPrefix
noncomputable section

variable {p : Base} {a : Aux} {N : Six} {x u v : Four} {y : Data}
  {f g P D : ℝ[X]} {b c d e h j : ℝ}

lemma normalized_range (hp : Head 24 P) (hd : Head 8 D) (h : HeadOK P D) :
    (normalizedResidual P D).natDegree ≤ 16 ∧ (normalizedResidual P D).coeff 15 = 0 := by
  let F := initial P D
  let z := baseZero P D
  let B := T z*L z
  let s := solveBase P D
  have ho : D-H s ∈ E := canonical_eight hd _ _ _ _ _
  obtain ⟨hh,hl,ht⟩ := pivot_same (P := P) ho rfl rfl
  obtain ⟨h₁,h₂,h₃⟩ := shift_rows hh hl ht P (jo P D)
  have hc : (P-core s (jo P D)).natDegree ≤ 18 := shift_cap hh ht (initial_cap hp hd h)
  refine ⟨reduce_cap hc (h₁.trans ?_) (h₂.trans ?_),h₃.trans ?_⟩
  · change F.coeff 18 + 2*omegaOne F = 0
    unfold omegaOne;ring
  · change F.coeff 17 + 2*omegaTwo F = 0
    unfold omegaTwo;ring
  change F.coeff 15 + 2*(omegaOne F*B.coeff 13 + omegaTwo F*B.coeff 14 + omegaThree F B) = 0
  unfold omegaThree;ring

lemma rows_assign (p : Base) (j : ℝ) (m : MainRows) :
    rows (assign p j m).2.1 (assign p j m).2.2 = m := by
  refine Prod.ext ?_ rfl
  funext i; fin_cases i <;> rfl

theorem recover_fits (hp : Head 24 P) (hd : Head 8 D) (h : HeadOK P D) :
    Fits (recover P D) P D := by
  have hr := normalized_range hp hd h
  refine ⟨?_,canonical_eight hd _ _ _ _ _⟩
  rw [completed,←sub_sub,recover,rows_assign]
  exact restore_mod _ hr.1 hr.2

theorem head_iff (hp : Head 24 P) (hd : Head 8 D) :
    HeadOK P D ↔ ∃! y, Fits y P D := by
  constructor
  · exact fun h => ⟨_,recover_fits hp hd h,fun _ hy => hy.unique.2.symm⟩
  rintro ⟨_,h,_⟩
  exact h.unique.1

end
end MultiplicationBudget.PairCReal

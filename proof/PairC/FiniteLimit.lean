module

public import PairC.Limits
public import PairC.Incidence

/-! PAIR-CHARTS. Finite square parameters give either a true square or an axial limit. -/
@[expose] public section
namespace MultiplicationBudget.PairC
open Filter Topology Set ABCCommon
noncomputable section

abbrev SquareFrame := SqData × ℝ × ℝ

def finiteFrame : Set SquareFrame := {z | Incidence z.1.1 z.1.2 z.2.1 z.2.2}

lemma incidence_iff (p : Base) (K : Six) (a B : ℝ) : Incidence p K a B ↔
    a^2 = K 0 ∧ a*lift₁ p K a B = B*K 1 ∧ a*lift₂ p K a B = B*K 2 ∧
    K 1*K 2 = 2*a^2*lift₃ p K a B ∧ K 1*lift₂ p K a B = 2*a*B*lift₃ p K a B ∧
    lift₁ p K a B*K 2 = 2*a*B*lift₃ p K a B ∧
    lift₁ p K a B*lift₂ p K a B = 2*B^2*lift₃ p K a B := by
  constructor
  · rintro ⟨a,b,c,d,e,f,g⟩;exact ⟨a,b,c,d,e,f,g⟩
  rintro ⟨a,b,c,d,e,f,g⟩;exact ⟨a,b,c,d,e,f,g⟩

lemma finite_closed : IsClosed finiteFrame := by
  simp only [finiteFrame,incidence_iff,ofPred_and,lift₁,lift₂,lift₃]
  repeat' first | apply IsClosed.inter | apply isClosed_eq
  all_goals fun_prop

lemma finite_limit {y : SqData} {p : ℕ → SqData} {x : ℕ → Four} {a B : ℝ}
    (h : ∀ n, q (p n).1 (x n) = (p n).2)
    (hp : Tendsto p atTop (𝓝 y)) (ha : Tendsto (fun i => x i 0) atTop (𝓝 a))
    (hb : Tendsto (fun i => x i 1) atTop (𝓝 B)) : Test y.1 y.2 := by
  have hm : (y,a,B) ∈ finiteFrame := by
    apply finite_closed.mem_of_tendsto (hp.prodMk_nhds (ha.prodMk_nhds hb))
    filter_upwards with n
    change Incidence (p n).1 (p n).2 (x n 0) (x n 1)
    rw [← h n]
    exact incidence _ _
  exact Incidence.test hm

end
end MultiplicationBudget.PairC

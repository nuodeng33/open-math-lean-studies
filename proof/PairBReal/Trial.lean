module

public import PairBReal.Product

/-! PAIR-CHARTS. The linear equations and the last three scalar equations are equivalent to a product record. -/
@[expose] public section
namespace MultiplicationBudget.PairBReal
open Filter Topology Set ABCCommon Polynomial PairB PairPrefix
noncomputable section

variable {p : Base} {u v : Four} {y : Data}
  {f g G D : ℝ[X]} {a b c d e h j k : ℝ}

lemma record_trial (p : Base) (u : Four) (b c f : ℝ) :
    exactTrial (record p u b c f) b (u 1) := by
  refine ⟨⟨rfl,rfl⟩,?_⟩
  have hn : n (record p u b c f) b = mix p u b (c+b*p 2) (f+b*p 3) := add_sub_cancel_left ..
  simp only [PairB.y,second,third,first,hn]
  funext i
  fin_cases i <;> simp [PairB.c,PairB.f,x,record,mix] <;> ring

lemma recover_mix (h : exactTrial y b k) :
    mix y.1 (readInput y b k) b (PairB.c y b) (PairB.f y b) = n y b := by
  have h₁ := congrFun h.2 0
  have h₂ := congrFun h.2 1
  have h₃ := congrFun h.2 2
  simp [PairB.y,x,h.1.1] at h₁ h₂ h₃
  funext i
  fin_cases i <;> simp [mix,readInput]
  · rfl
  · unfold second;ring
  · unfold third;ring
  · unfold PairB.c at *
    linear_combination -h₁
  · unfold PairB.f at *
    linear_combination -h₂
  linear_combination -h₃

lemma record_id (h : exactTrial y b k) :
    record y.1 (readInput y b k) b (y.2.1 0) (y.2.1 1) = y := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext i;fin_cases i <;> simp [record,h.1.1,h.1.2]
  change b • Z y.1 + mix y.1 (readInput y b k) b (PairB.c y b) (PairB.f y b) = y.2.2
  rw [recover_mix h,n,add_sub_cancel]

end
end MultiplicationBudget.PairBReal

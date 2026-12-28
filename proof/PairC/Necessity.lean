module

public import PairC.InfiniteSquare
public import PairC.FiniteLimit

/-! PAIR-CHARTS. Exhaustion of the moving square image by two affine charts. -/
@[expose] public section
namespace MultiplicationBudget.PairC
open Filter Topology Set ABCCommon
noncomputable section

def infiniteFrame : Set SquareFrame := {z | Reciprocal z.1.1 z.1.2 z.2.1 z.2.2}

lemma infinite_closed : IsClosed infiniteFrame := by
  simp only [infiniteFrame,Reciprocal,ofPred_and,W₁,W₂,W₃]
  repeat' first | apply IsClosed.inter | apply isClosed_eq
  all_goals fun_prop

lemma infinite_limit {y : SqData} {p : ℕ → SqData} {x : ℕ → Four} {a : ℝ}
    (h : ∀ n, q (p n).1 (x n) = (p n).2)
    (hp : Tendsto p atTop (𝓝 y)) (ha : Tendsto (fun i => x i 0) atTop (𝓝 a))
    (hb : Escapes (fun i => x i 1)) : Test y.1 y.2 := by
  have hm : (y,a,(0:ℝ)) ∈ infiniteFrame := by
    apply infinite_closed.mem_of_tendsto (hp.prodMk_nhds (ha.prodMk_nhds hb.1))
    filter_upwards [hb.2] with n hn
    change Reciprocal (p n).1 (p n).2 (x n 0) (x n 1)⁻¹
    rw [← h n]
    exact (incidence _ _).inverse hn
  exact Reciprocal.test hm

lemma square_cases {y : SqData} {p : ℕ → SqData} {x : ℕ → Four} {a : ℝ}
    (h : ∀ n, q (p n).1 (x n) = (p n).2)
    (hp : Tendsto p atTop (𝓝 y)) (ha : Tendsto (fun i => x i 0) atTop (𝓝 a)) :
    Test y.1 y.2 := by
  rcases finite_or_escape (fun i => x i 1) with ⟨B,k,hk,hB⟩|he
  · exact finite_limit (p := p ∘ k) (x := x ∘ k) (fun i => h (k i))
      (hp.comp hk.tendsto_atTop) (ha.comp hk.tendsto_atTop) hB
  exact infinite_limit h hp ha he

theorem necessary {y : SqData} (h : y ∈ closure squareGraph) : Test y.1 y.2 := by
  obtain ⟨p,hm,hp⟩ := mem_closure_iff_seq_limit.mp h
  change ∀ n, ∃ x, q (p n).1 x = (p n).2 at hm
  choose x hx using hm
  have ha : Tendsto (fun i => (x i 0)^2) atTop (𝓝 (y.2 0)) := by
    refine (tendsto_pi_nhds.mp (show Tendsto (fun n => (p n).2) atTop (𝓝 y.2) from continuous_snd.continuousAt.tendsto.comp hp) 0).congr' ?_
    filter_upwards with n
    rw [←hx n]
    rfl
  obtain ⟨a,k,hk,hA⟩ := bounded_subsequence _ _ ha
  exact square_cases (x := x ∘ k) (p := p ∘ k) (fun i => hx (k i))
    (hp.comp hk.tendsto_atTop) hA

end
end MultiplicationBudget.PairC

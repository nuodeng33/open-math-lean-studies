import GraphRealValuation
namespace ChapterSixVolume
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
/-- Continuity of the actual graph evaluator. The recursion is on node
indices, not a large expanded polynomial. The evaluator's zero fallback
also makes the statement true without topological assumptions. -/
theorem evalGraphReal_continuous {α:Type*} [TopologicalSpace α]
    (g:Array GraphOp) (x:α→ℕ→ℝ)
    (hx:∀ i,Continuous (fun v=>x v i)) (i:ℕ):
    Continuous (fun v=>evalGraphReal g (x v) i):=by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases hg:g[i]? with
    | none =>
      have he:(fun v=>evalGraphReal g (x v) i)=(fun _ :α=>0):=by
        funext v; rw [evalGraphReal,hg]
      rw [he]; exact continuous_const
    | some op =>
      cases op with
      | input j =>
        have he:(fun v=>evalGraphReal g (x v) i)=(fun v=>x v j):=by
          funext v; rw [evalGraphReal,hg]
        rw [he]; exact hx j
      | const a b =>
        have he:(fun v=>evalGraphReal g (x v) i)=(fun _ :α=>(a:ℝ)/(b:ℝ)):=by
          funext v; rw [evalGraphReal,hg]
        rw [he]; exact continuous_const
      | add j k =>
        by_cases h : j < i ∧ k < i
        · have he:(fun v=>evalGraphReal g (x v) i)=
              (fun v=>evalGraphReal g (x v) j+evalGraphReal g (x v) k):=by
            funext v; rw [evalGraphReal,hg]; simp only [h.1,h.2,dite_eq_left]
          rw [he]; exact (ih j h.1).add (ih k h.2)
        · have he:(fun v=>evalGraphReal g (x v) i)=(fun _ :α=>0):=by
            funext v
            rw [evalGraphReal,hg]
            by_cases hj : j < i
            · have hk : ¬k < i:=fun hk=>h ⟨hj,hk⟩
              simp [hj,hk]
            · simp [hj]
          rw [he]; exact continuous_const
      | sub j k =>
        by_cases h : j < i ∧ k < i
        · have he:(fun v=>evalGraphReal g (x v) i)=
              (fun v=>evalGraphReal g (x v) j-evalGraphReal g (x v) k):=by
            funext v; rw [evalGraphReal,hg]; simp only [h.1,h.2,dite_eq_left]
          rw [he]; exact (ih j h.1).sub (ih k h.2)
        · have he:(fun v=>evalGraphReal g (x v) i)=(fun _ :α=>0):=by
            funext v
            rw [evalGraphReal,hg]
            by_cases hj : j < i
            · have hk : ¬k < i:=fun hk=>h ⟨hj,hk⟩
              simp [hj,hk]
            · simp [hj]
          rw [he]; exact continuous_const
      | mul j k =>
        by_cases h : j < i ∧ k < i
        · have he:(fun v=>evalGraphReal g (x v) i)=
              (fun v=>evalGraphReal g (x v) j*evalGraphReal g (x v) k):=by
            funext v; rw [evalGraphReal,hg]; simp only [h.1,h.2,dite_eq_left]
          rw [he]; exact (ih j h.1).mul (ih k h.2)
        · have he:(fun v=>evalGraphReal g (x v) i)=(fun _ :α=>0):=by
            funext v
            rw [evalGraphReal,hg]
            by_cases hj : j < i
            · have hk : ¬k < i:=fun hk=>h ⟨hj,hk⟩
              simp [hj,hk]
            · simp [hj]
          rw [he]; exact continuous_const


#print axioms evalGraphReal_continuous
end
end ChapterSixVolume

import JetWords.Step
namespace JetWords
open ChapterSixVolume
noncomputable section
variable {m : Layout}

theorem count_fold (m : Layout) (data : Array Input) (ops : List GraphOp) (s : State) :
    (ops.foldl (pushNode m data) s).count = s.count + ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih =>
    rw [List.foldl_cons, ih, List.length_cons]
    simp only [pushNode]
    omega

theorem ok_prefix (m : Layout) (data : Array Input) (ops : List GraphOp) (s : State)
    (h : (ops.foldl (pushNode m data) s).ok = true) : s.ok = true := by
  induction ops generalizing s with
  | nil => exact h
  | cons op rest ih =>
    rw [List.foldl_cons] at h
    have hs := ih _ h
    simp only [pushNode, Bool.and_eq_true] at hs
    exact hs.1.1

theorem evolve (data : Array Input) (ops : List GraphOp)
    {v : X m → ℝ} (x y : ℕ → ℝ) (hm : m.valid = true) (hv : UnitBox v)
    (s : State) (hsize : s.count + ops.length ≤ m.k)
    (realizes : ∀ i op, ops[i]? = some op → y (s.count+i) = graphOpReal x y op)
    (valid : ∀ j, GraphOp.input j ∈ ops → Within (data.getD j default) v (x j))
    {u : Fin m.k → ℝ} (hu : UnitBox u) (hs : Represents s v u y)
    (ht : (ops.foldl (pushNode m data) s).ok = true) :
    ∃ w : Fin m.k → ℝ, UnitBox w ∧ Represents (ops.foldl (pushNode m data) s) v w y := by
  induction ops generalizing s u with
  | nil => exact ⟨u,hu,hs⟩
  | cons op rest ih =>
    rw [List.length_cons] at hsize
    rw [List.foldl_cons] at ht ⊢
    have step := ok_prefix _ _ _ _ ht
    simp only [pushNode,Bool.and_eq_true] at step
    have hr := value_response hm (by omega : s.count < m.k) hv hu hs data x op step.1.2
      (fun j he => valid j (List.mem_cons.mpr (Or.inl he.symm)))
    have hy : y s.count = graphOpReal x y op := realizes 0 op rfl
    rw [← hy] at hr
    obtain ⟨w,hw,hnew⟩ := next_response hs data op hr step.2
    refine ih _ ?_ ?_ (fun j h => valid j (List.mem_cons_of_mem _ h)) hw hnew ht
    · simp only [pushNode]; omega
    · intro i z hi
      have hit := realizes (i+1) z (by simpa using hi)
      simpa only [pushNode, Nat.add_assoc, Nat.add_comm 1 i] using hit

theorem graph_sound (m : Layout) (data : Array Input) {ops : Array GraphOp}
    (hm : m.valid = true) (hlen : ops.size ≤ m.k)
    (hok : (evaluate m data ops).ok = true) {v : X m → ℝ} (hv : UnitBox v)
    {x y : ℕ → ℝ} (hr : GraphRealizes ops x y)
    (hi : ∀ j, GraphOp.input j ∈ ops.toList → Within (data.getD j default) v (x j)) :
    ∃ u : Fin m.k → ℝ, UnitBox u ∧ Represents (evaluate m data ops) v u y := by
  refine evolve data ops.toList x y hm hv start ?_ ?_ hi
    (u:=fun _ => 0) (by intro j; simp) ?_ hok
  · simpa [start] using hlen
  · intro i op h
    simpa [start] using hr i op (by simpa using h)
  · intro j hj
    exact False.elim (Nat.not_lt_zero _ hj)

#print axioms graph_sound
end
end JetWords

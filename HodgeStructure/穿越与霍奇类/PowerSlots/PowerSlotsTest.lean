import PowerSlotsSeparate

namespace PowerSlots

variable {I J K : Type} [Field K] [DecidableEq I]

def Checks (T : Box I J K →ₗ[K] Box I J K) (i : I) (j : J) (u v : K) : Prop :=
  (∀ z, cut i j 0 z = 0 → cut i j 0 (T z) = 0) ∧
  (∀ a b, ∀ z, cut a b 1 z = 0 → cut a b 1 (T z) = 0) ∧
  (∀ a b, ∀ z, cut a b (-1) z = 0 → cut a b (-1) (T z) = 0) ∧
  (∀ z, cut i j u z = 0 → cut i j v (T z) = 0)

theorem ray_zero (i : I) (j : J) : ray i j (0:K) = 0 := by
  ext y r
  simp [ray]

theorem all_cuts [CharZero K] [Fintype I] {u v : K} {i : I} {j : J}
    {T : Box I J K →ₗ[K] Box I J K} (h : Checks T i j u v) :
    (∃ c : K, ∀ z, T z = c • z) ∧ (u ≠ v → T = 0) := by
  obtain ⟨ha,hb,hc,hd⟩ := h
  have ht : Locked T := by
    refine ⟨?_, fun a b => ⟨cuts_to_graph (hb a b), cuts_to_graph (hc a b)⟩⟩
    simpa [ray_zero] using cuts_to_graph ha
  exact ⟨graph_scalar ht i j, fun hne => distinct_scalar ht hne i j (cuts_to_graph hd)⟩

end PowerSlots

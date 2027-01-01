import EdgeCodeCubic

namespace EdgeCode

variable {V : Type*} {E : V → V → Prop} {v : V}
    {s : ℕ} {n : V → ℕ}

theorem minimal_input (E : V → V → Prop) (v : V) (hs : Odd s) :
    boundary E v (fun _ => 1) s := by
  exact ⟨fun _ _ _ => rfl, by simp [parity, bit_one hs]⟩

variable [Fintype V]

theorem minimum_size : cost (fun _ : V => 1) = Fintype.card V := by
  simp [cost]

theorem floor_vertices (g : linked E v) (h : boundary E v n s) (hs : Odd s) :
    Fintype.card V ≤ cost n := by
  rw [← minimum_size (V := V)]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨k,hk⟩ := occupied g h hs i
  exact show 1 ≤ n i by omega

theorem unique_counts (g : linked E v) (h : boundary E v n s)
    (hs : Odd s) (hc : cost n ≤ Fintype.card V) : n = fun _ => 1 := by
  by_contra he
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  have ht : cost (fun _ : V => 1) < cost n := by
    apply Finset.sum_lt_sum
    · intro j _
      obtain ⟨k,hk⟩ := occupied g h hs j
      exact show 1 ≤ n j by omega
    · obtain ⟨k,hk⟩ := occupied g h hs i
      change n i ≠ 1 at hi
      exact ⟨i, Finset.mem_univ _, show 1 < n i by omega⟩
  rw [minimum_size] at ht
  omega

theorem exposed (g : linked E v) (hs : Odd s) (m : ℕ) :
    (∃ n, boundary E v n s ∧ cost n ≤ m) ↔ Fintype.card V ≤ m :=
  ⟨fun ⟨_,h,hc⟩ => (floor_vertices g h hs).trans hc,
    fun hm => ⟨_,minimal_input E v hs, minimum_size.le.trans hm⟩⟩

end EdgeCode

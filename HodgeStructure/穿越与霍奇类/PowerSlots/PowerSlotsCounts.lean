import PowerSlotsBalance

namespace PowerSlots

open Finset

theorem uniform_slots {p n : ℕ} (hp : 0 < p) (hn : 0 < n) (k : ℕ) :
    ∃ M D L : ℕ, 0 < M ∧ 0 < D ∧ ∀ t : ℕ, L < t → D ∣ t →
    ∃ c : Slot p → ℕ, (∀ i, k < c i) ∧
      ∀ m : ℕ, (∑ i, c i * (m * (t + positions M i))^p) =
        ((∑ i, c i) + n) * (m * t)^p := by
  obtain ⟨M,a,b,hM,h⟩ := prepare hp hn
  obtain ⟨L,D,hD,hc⟩ := counts_exist h k
  refine ⟨M,D,L,hM,hD, fun t ht hd => ?_⟩
  obtain ⟨c,hc',he⟩ := hc t ht hd
  refine ⟨c,hc',fun m => ?_⟩
  have hu := restore (u := @positions p M) h t c he
  calc
    _ = m^p * ∑ i, c i * (t + positions M i)^p := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [mul_pow]
      ring
    _ = _ := by rw [hu, mul_pow]; ring

theorem positive_offsets {p M : ℕ} (hM : 0 < M) (i : Slot p) :
    0 < positions M i := by
  rcases i with (i|i)
  · exact Nat.succ_pos i.val
  exact Nat.mul_pos hM (Nat.succ_pos i.val)

theorem one_offset {p : ℕ} (hp : 0 < p) (M : ℕ) :
    ∃ i : Slot p, positions M i = 1 := ⟨Sum.inl ⟨0,hp⟩,rfl⟩

end PowerSlots

import PowerSlotsPositive

namespace PowerSlots

def Schedule {ι : Type} [Fintype ι] (p n : ℕ) (u a b : ι → ℚ) : Prop :=
  (∀ i, 0 < a i) ∧ (∀ i, Whole (b i)) ∧ coef p u a 1 = n ∧
  ∀ j : ℕ, j < p → coef p u b (j+1) + coef p u a (j+2) = 0

theorem prepare {p n : ℕ} (hp : 0 < p) (hn : 0 < n) :
    ∃ (M : ℕ) (a b : Slot p → ℚ), 0 < M ∧ Schedule p n (axis M) a b := by
  obtain ⟨v,hv,hf⟩ := first_slope hp hn
  obtain ⟨M,b,hM,hb,hc⟩ := intercepts p v
  let w (i : Fin p) := v i / M
  obtain ⟨a,ha,he⟩ := steer hM w (fun i => div_pos (hv _) (by positivity))
  refine ⟨M, a, Sum.elim b (fun _ => 0), hM, ha, ?_, ?_, fun j hj => ?_⟩
  · rintro (i|i)
    · exact hb i
    exact ⟨0,by simp⟩
  · exact (he ⟨0,hp⟩).trans ((scale_start v hM).trans hf)
  rw [zero_left]
  have h : coef p (axis M) a (j+2) = coef p (large M) w (j+2) := by
    by_cases hj' : j+1 < p
    · exact he ⟨j+1,hj'⟩
    rw [show j+2=p+1 from by omega, high_zero, high_zero]
  rw [h]
  exact hc ⟨j,hj⟩

end PowerSlots

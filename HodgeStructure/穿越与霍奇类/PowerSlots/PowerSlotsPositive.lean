import PowerSlotsStretch

namespace PowerSlots

variable {p M : ℕ}

theorem steer (hM : 0 < M) (w : Fin p → ℚ) (hw : ∀ i, 0 < w i) :
    ∃ a : Slot p → ℚ, (∀ i, 0 < a i) ∧
      ∀ j : Fin p, coef p (axis M) a (j.val+1) = coef p (large M) w (j.val+1) := by
  obtain ⟨x,hx⟩ := solve (large M) (large_inj hM) (fun i => (large_pos hM i).ne')
    (fun j : Fin p => moment small (fun _ => 1) (j.val+1))
  obtain ⟨N,hN,hxN⟩ := expand_gap w x hw
  have hq : (0:ℚ) < N := by exact_mod_cast hN
  refine ⟨Sum.elim (fun _ => 1 / (N:ℚ)) (fun i => w i - x i / N), ?_, fun j => ?_⟩
  · rintro (i|i)
    · change (0:ℚ) < 1 / (N:ℚ)
      positivity
    change 0 < w i - x i / N
    rw [sub_pos, div_lt_iff₀ hq, mul_comm (w i)]
    exact hxN i
  unfold coef
  rw [split_moment]
  congr 1
  have eq := hx j
  unfold moment at eq ⊢
  simp_rw [sub_mul, Finset.sum_sub_distrib, div_mul_eq_mul_div, div_eq_mul_inv, ← Finset.sum_mul]
  simp only [one_mul] at eq ⊢
  rw [eq]
  ring

theorem high_zero {ι : Type} [Fintype ι] (p : ℕ) (u a : ι → ℚ) :
    coef p u a (p+1) = 0 := by
  simp [coef]

end PowerSlots

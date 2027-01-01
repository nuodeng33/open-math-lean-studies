import PowerSlotsWeights

namespace PowerSlots

variable {p : ℕ}

def coef {ι : Type} [Fintype ι] (p : ℕ) (u a : ι → ℚ) (j : ℕ) : ℚ :=
  (p.choose j : ℚ) * moment u a j

theorem intercepts (p : ℕ) (a : Fin p → ℚ) :
    ∃ (M : ℕ) (b : Fin p → ℚ), 0 < M ∧ (∀ i, Whole (b i)) ∧
      ∀ j : Fin p, coef p small b (j.val+1) +
        coef p (large M) (fun i => a i / M) (j.val+2) = 0 := by
  let v := fun j : Fin p => -coef p small a (j.val+2) / (p.choose (j.val+1) : ℚ)
  obtain ⟨M,b,hM,hb,he⟩ := shift_moments small small_inj
    (fun i => (small_pos i).ne') v
  refine ⟨M,b,hM,hb,fun j => ?_⟩
  have hc : (p.choose (j.val+1) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos j.isLt).ne'
  have hq : (M:ℚ) ≠ 0 := by positivity
  have scale : moment (large M) (fun i => a i / M) (j.val+2) =
      (M:ℚ)^(j.val+1)*moment small a (j.val+2) := by
    unfold moment large
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_pow, show (M:ℚ)^(j.val+2) = (M:ℚ)^(j.val+1)*M from pow_succ _ _]
    field_simp
  unfold coef
  rw [he,scale]
  unfold v coef
  field_simp
  ring

theorem first_slope {n : ℕ} (hp : 0 < p) (hn : 0 < n) :
    ∃ a : Fin p → ℚ, (∀ i, 0 < a i) ∧ coef p small a 1 = n := by
  refine ⟨fun i => (n:ℚ) / (p*p*small i), fun i => ?_, ?_⟩
  · have hi := small_pos i
    positivity
  have he : ∀ i : Fin p, (n:ℚ) / (p*p*small i) * small i ^ 1 =
        (n:ℚ) / (p*p) := by
    intro i
    have hi := small_pos i
    rw [pow_one]
    field_simp
  unfold coef moment
  simp_rw [he]
  simp
  field_simp

end PowerSlots

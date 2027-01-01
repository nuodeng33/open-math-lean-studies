import PowerSlotsBasis

namespace PowerSlots

variable {p : ℕ}

theorem shift_moments (u : Fin p → ℚ) (hu : Function.Injective u)
    (h0 : ∀ i, u i ≠ 0) (v : Fin p → ℚ) :
    ∃ (M : ℕ) (b : Fin p → ℚ), 0 < M ∧ (∀ i, Whole (b i)) ∧
      ∀ j : Fin p, moment u b (j.val+1) = (M:ℚ)^(j.val+1) * v j := by
  choose g hg using fun j : Fin p =>
    solve u hu h0 (fun k => if k = j then v j else 0)
  obtain ⟨M,hM,hgM⟩ := denominator (fun z : Fin p × Fin p => g z.1 z.2)
  refine ⟨M, fun i => ∑ j : Fin p, (M:ℚ)^(j.val+1) * g j i, hM, ?_, ?_⟩
  · intro i
    apply whole_sum
    intro j
    rw [pow_succ, mul_assoc]
    apply whole_mul _ (hgM (j,i))
    exact ⟨(M:ℤ)^j.val, by simp⟩
  intro k
  unfold moment
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  change ∑ j : Fin p, (M:ℚ)^(j.val+1) * moment u (g j) (k.val+1) = _
  simp [hg]

def small (i : Fin p) : ℚ := (i.val:ℚ)+1

theorem small_pos (i : Fin p) : 0 < small i := by
  unfold small
  positivity

theorem small_inj : Function.Injective (@small p) := by
  intro i j hij
  exact Fin.ext (by exact_mod_cast add_right_cancel (show (i.val:ℚ)+1=(j.val:ℚ)+1 from hij))

def large (M : ℕ) (i : Fin p) : ℚ := (M:ℚ)*small i

theorem large_pos {M : ℕ} (hM : 0 < M) (i : Fin p) : 0 < large M i :=
  mul_pos (by exact_mod_cast hM) (small_pos i)

theorem large_inj {M : ℕ} (hM : 0 < M) : Function.Injective (@large p M) := by
  intro i j h
  exact small_inj (mul_left_cancel₀ (show (M : ℚ) ≠ 0 by positivity) h)

end PowerSlots

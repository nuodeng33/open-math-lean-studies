import OddPhase

namespace OddSource

variable {ι : Type*} [Fintype ι] [Nonempty ι] {x : ι → ℂ} {y : ℂ}

theorem centeredWeights (h : ∑ i, x i = 0)
    (hw : ∀ i, x i + y = 0 ∨ x i + y = 1)
    (hy : phase y = 1) : ∀ i, x i = 0 := by
  classical
  let d := Fintype.card ι
  let F := Finset.univ.filter (fun i => x i + y = 1)
  have hd : d ≠ 0 := Fintype.card_ne_zero
  have hn : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  have he : (d : ℂ) * y = F.card := by
    calc
      _ = ∑ i, (x i + y) := by rw [Finset.sum_add_distrib, h, zero_add,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ∑ i, (if x i + y = 1 then (1 : ℂ) else 0) := by
        refine Finset.sum_congr rfl ?_
        intro i _
        rcases hw i with hh|hh <;> simp [hh]
      _ = _ := Finset.sum_boole _ _
  have hmul := phaseCount hd he hy
  by_cases hz : F.card = 0
  · rw [hz, Nat.cast_zero] at he
    have hh := (mul_eq_zero.mp he).resolve_left hn
    have hi : ∀ i, x i + y ≠ 1 := fun i =>
      Finset.card_filter_eq_zero_iff.mp hz i (Finset.mem_univ i)
    intro i
    simpa only [hh, add_zero] using ((hw i).resolve_right (hi i))
  · have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hmul
    have hF : F = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [Finset.card_univ]; exact hle)
    rw [hF, Finset.card_univ] at he
    have hh : y = 1 := mul_left_cancel₀ hn (he.trans (mul_one _).symm)
    intro i
    have hi : x i + y = 1 := (Finset.mem_filter.mp (show i ∈ F by
      rw [hF]
      exact Finset.mem_univ _)).2
    simpa only [hh, add_eq_right] using hi

theorem blockScalar (h : ∑ i, x i = 0)
    (hw : ∀ i, x i + y = 0 ∨ x i + y = 1) :
    (∀ i, phase (x i) = (phase y)⁻¹) ∧
    (phase y)⁻¹ ^ Fintype.card ι = 1 ∧
    ((phase y)⁻¹ = 1 ↔ ∀ i, x i = 0) := by
  have hf := fun i => phaseSame (hw i)
  refine ⟨hf, phasePower h hf, ?_, ?_⟩
  · intro hh
    exact centeredWeights h hw (inv_eq_one.mp hh)
  · intro hx
    obtain ⟨i⟩ := ‹Nonempty ι›
    rw [← hf i, hx i, phaseZero]

end OddSource

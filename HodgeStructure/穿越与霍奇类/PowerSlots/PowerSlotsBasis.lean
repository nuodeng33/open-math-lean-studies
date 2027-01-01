import PowerSlotsMoment

namespace PowerSlots

def Whole (x : ℚ) : Prop := ∃ z : ℤ, (z : ℚ) = x

theorem whole_nat (k : ℕ) : Whole k := ⟨k, by simp⟩

theorem whole_add {x y : ℚ} (hx : Whole x) (hy : Whole y) : Whole (x + y) := by
  obtain ⟨v,rfl⟩ := hx
  obtain ⟨w,rfl⟩ := hy
  exact ⟨v+w, by simp⟩

theorem whole_mul {x y : ℚ} (hx : Whole x) (hy : Whole y) : Whole (x * y) := by
  obtain ⟨v,rfl⟩ := hx
  obtain ⟨w,rfl⟩ := hy
  exact ⟨v*w, by simp⟩

theorem whole_sum {ι : Type} [Fintype ι] (x : ι → ℚ) (h : ∀ i, Whole (x i)) :
    Whole (∑ i, x i) := by
  choose z hz using h
  refine ⟨∑ i, z i, ?_⟩
  simp [hz]

theorem denominator {ι : Type} [Fintype ι] (x : ι → ℚ) :
    ∃ M : ℕ, 0 < M ∧ ∀ i, Whole (M * x i) := by
  refine ⟨∏ i, (x i).den, Finset.prod_pos fun i _ => (x i).den_pos, ?_⟩
  intro i
  obtain ⟨k,hk⟩ := Finset.dvd_prod_of_mem (fun j => (x j).den) (Finset.mem_univ i)
  rw [hk, mul_comm (x i).den, Nat.cast_mul, mul_assoc]
  apply whole_mul (whole_nat _)
  exact ⟨(x i).num, by rw [mul_comm, Rat.mul_den_eq_num]⟩

theorem nat_of_whole {x : ℚ} (h : Whole x) (h' : 0 ≤ x) :
    ∃ k : ℕ, (k : ℚ) = x := by
  obtain ⟨a, rfl⟩ := h
  have ha : 0 ≤ a := by exact_mod_cast h'
  exact ⟨a.toNat, by exact_mod_cast Int.toNat_of_nonneg ha⟩

end PowerSlots

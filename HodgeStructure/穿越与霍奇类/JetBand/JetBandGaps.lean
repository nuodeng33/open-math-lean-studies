import JetBandOrder

namespace JetBand

/-- A quotient supported in positive ideal powers in columns
below N, avoiding the exceptional column 1. -/
structure Gap (a b : ℕ → ℕ) (N : ℕ) : Prop where
  le : ∀ i, a i ≤ b i
  columns : ∀ i, a i < b i → 0 < a i ∧ i ≠ 1 ∧ i < N

variable {m p : ℕ}

theorem line_to_high (hm : 2 ≤ m) (hp : 2 ≤ p) :
    Gap (line m p) (high m p) 1 := by
  refine ⟨fun _ => le_max_right _ _, ?_⟩
  intro i hi
  unfold high at hi
  have he : i = 0 := by
    by_contra h
    have h' : order m p i ≤ line m p i := later_order hm (by omega)
    omega
  subst i
  have hc := cut_large hm hp
  unfold line
  omega

theorem tail_le (m p i : ℕ) : tail m p i ≤ line m p i := by
  unfold tail
  split <;> simp

theorem low_to_tail (hm : 2 ≤ m) (hp : 2 ≤ p) :
    Gap (low m p) (tail m p) p := by
  have hn (i : ℕ) (hi : p ≤ i) : low m p i = 0 ∧ tail m p i = 0 := by
    simp [tail,low,order,Nat.sub_eq_zero_of_le hi,not_lt.mpr hi]
  constructor
  · intro i
    by_cases h : i < p
    · rw [tail,ite_eq_left h]
      exact min_le_right _ _
    · obtain ⟨h1,h2⟩ := hn i (by omega)
      omega
  · intro i hi
    have h : i < p := by
      by_contra h
      obtain ⟨h1,h2⟩ := hn i (by omega)
      omega
    rw [tail,ite_eq_left h] at hi
    unfold low at hi ⊢
    have hm' : 0 < order m p i :=
      Nat.mul_pos (by omega) (Nat.sub_pos_of_lt h)
    have hc := cut_large hm hp
    have hl : 0 < line m p i := by unfold line; omega
    refine ⟨by omega, ?_, h⟩
    rintro rfl
    rw [coincident] at hi
    omega

theorem low_descends (hm : 2 ≤ m) (p : ℕ) : Descends (low m p) := by
  intro i
  have h := line_descends m p i
  have h' := order_descends hm p i
  unfold low
  omega

theorem high_descends (hm : 2 ≤ m) (p : ℕ) : Descends (high m p) := by
  intro i
  have h := line_descends m p i
  have h' := order_descends hm p i
  unfold high
  omega

theorem tail_descends (m p : ℕ) : Descends (tail m p) := by
  intro i
  have h := line_descends m p i
  unfold tail
  split <;> split <;> omega

theorem residual_positive (hm : 2 ≤ m) (hp : 2 ≤ p) :
    1 ≤ line m p p ∧ 2 ≤ line m p (p-1) := by
  have h := cut_large hm hp
  unfold line
  omega

end JetBand

import RhoRows

namespace DoublePlane
variable {V : Type*} [AddCommGroup V] [Module ℚ V] {v : ℕ → ℕ → V}

theorem first (h : Vanish v) : v 1 0 = 0 := by
  have hx := h.dx 1 0 (by decide)
  have hy := h.dy 1 0 (by decide)
  have h15 : v 1 5 = 0 := mid (turn h) 5 (by decide) (by decide)
  norm_num [reflect,h15,mid h 5 (by decide) (by decide)] at hx hy
  linear_combination (norm := module) (-1/3:ℚ) • hx - (2/3:ℚ) • hy

theorem start (h : Vanish v) : v 0 0 = 0 := by
  have hy := h.dy 0 0 (by decide)
  have h14 : v 1 4 = 0 := mid (turn h) 4 (by decide) (by decide)
  norm_num [reflect,h14,(edge h 5 (by decide) (by decide)).1] at hy
  exact hy

theorem axis_short (h : Vanish v) (i : ℕ) (hi : i ≤ 7) : v i 0 = 0 := by
  match i with
  | 0 => exact start h
  | 1 => exact first h
  | 2 => exact (two h).1
  | a+3 => exact (edge h _ (by omega) hi).1

theorem axis (h : Vanish v) (i : ℕ) (hi : i ≤ 12) : v i 0 = 0 := by
  by_cases hc : i ≤ 7
  · exact axis_short h i hc
  have hy := h.dy 0 (i-5) (by omega)
  simp only [reflect,show i-5+5=i by omega,
    axis_short h (i-5) (by omega),h.interior (i-5+1) 4 (by omega) (by omega) (by omega)] at hy
  linear_combination (norm := module) (1/3:ℚ) • hy

theorem strip (h : Vanish v) (i : ℕ) (hi : i ≤ 11) : v i 1 = 0 := by
  by_cases h1 : i = 0
  · subst i
    exact first (turn h)
  by_cases h2 : i = 1
  · subst i
    exact (two h).2
  by_cases h3 : i ≤ 6
  · exact mid h _ (by omega) h3
  have hh := (edge h (i-4) (by omega) (by omega)).2
  rwa [show i-4+4=i by omega] at hh

theorem exhausted (h : Vanish v) (i j : ℕ) (ht : i+j ≤ 12) : v i j = 0 := by
  by_cases h1 : i = 0
  · subst i
    exact axis (turn h) j (by omega)
  by_cases h2 : j = 0
  · subst j
    exact axis h i ht
  by_cases h3 : i = 1
  · subst i
    exact strip (turn h) j (by omega)
  by_cases h4 : j = 1
  · subst j
    exact strip h i (by omega)
  exact h.interior _ _ (by omega) (by omega) ht

end DoublePlane
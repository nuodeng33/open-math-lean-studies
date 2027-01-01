import DefectStepBase

noncomputable section
namespace DefectStep.Graded

variable {X : Graded}

theorem shifted (j r : ℕ) (v : X.V) (hv : v ∈ X.A (-(j : ℤ))) :
    (X.L ^ r) v ∈ X.A (-(j : ℤ) + 2 * (r : ℤ)) := by
  induction r with
  | zero => simpa using hv
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp]
    have h := X.shift _ _ ih
    rw [show -(j : ℤ) + 2 * (r : ℤ) + 2 = -(j : ℤ) + 2 * ((r+1 : ℕ) : ℤ)
          by omega] at h
    exact h

theorem fill (j : ℕ) (now : X.Top j) (next : X.Hard (j + 2)) : X.Hard j := by
  intro y hy
  have step := X.shift _ y hy
  rw [show (j : ℤ) + 2 = ((j + 2 : ℕ) : ℤ) by omega] at step
  obtain ⟨c, hc, ec⟩ := next _ step
  have stay := shifted (j+2) (j+1) c hc
  rw [show -((j + 2 : ℕ) : ℤ) + 2 * ((j + 1 : ℕ) : ℤ) = (j : ℤ)
         by omega] at stay
  have kill : X.L (y - (X.L ^ (j+1)) c) = 0 := by
    rw [map_sub, ← mul_apply_eq_comp, ← pow_succ', ec, sub_self]
  obtain ⟨a,ha,ea⟩ := now _ ((X.A _).sub_mem hy stay) kill
  have up := X.shift _ c hc
  rw [show -((j + 2 : ℕ) : ℤ) + 2 = -(j : ℤ) by omega] at up
  refine ⟨a + X.L c, (X.A _).add_mem ha up, ?_⟩
  rw [map_add, ea, ← mul_apply_eq_comp (X.L ^ j) X.L c, ← pow_succ, sub_add_cancel]

def Bounded (X : Graded) (d : ℕ) : Prop :=
  ∀ j : ℕ, d < j → ∀ x ∈ X.A (j : ℤ), x = 0

theorem all_steps {d : ℕ} (b : X.Bounded d) (h : ∀ j ≤ d, X.Top j)
    (j : ℕ) : X.Hard j := by
  suffices step : ∀ n : ℕ, ∀ k : ℕ, d < k + n → X.Hard k by
    exact step (d+1) j (by omega)
  intro n
  induction n with
  | zero =>
    intro k bound y hy
    refine ⟨0, (X.A _).zero_mem, ?_⟩
    rw [map_zero, b k (by omega) y hy]
  | succ n ih =>
    intro k bound
    by_cases kn : k ≤ d
    · exact fill k (h k kn) (ih (k+2) (by omega))
    · intro y hy
      refine ⟨0, (X.A _).zero_mem, ?_⟩
      rw [map_zero, b k (by omega) y hy]

end DefectStep.Graded

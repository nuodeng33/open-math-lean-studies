import NodeSlantForm

namespace NodeSlant
noncomputable section

open Polynomial Function

variable {g r : ℕ}

abbrev Probe (g r : ℕ) := Fin g × Fin g × Fin (r+1)

def value (k : Fin (r+1)) : ℚ := k.val

def query (x : Tensor g r) (s : List (Probe g r)) : Tensor g r :=
  s.foldl (fun y p => act y p.1 p.2.1 (value p.2.2)) x

def Miss (x : Tensor g r) (k : ℕ) : Prop :=
  ∀ s : List (Probe g r), s.length ≤ k → ∀ w, height w = 0 → query x s w = 0

theorem value_inj (r : ℕ) : Injective (value (r := r)) := by
  intro i j h
  exact Fin.ext (Nat.cast_injective (R := ℚ) h)

theorem miss_step (x : Tensor g r) {k : ℕ} (h : Miss x (k+1)) (i j : Fin g)
    (t : Fin (r+1)) : Miss (act x i j (value t)) k := by
  intro s hs w hw
  exact h ((i,j,t) :: s) (by simpa only [List.length_cons] using Nat.succ_le_succ hs) w hw

theorem sample (x : Tensor g r) (i j : Fin g) (is : List (Fin g × Fin g)) (w : Word g r)
    (h : ∀ t : Fin (r+1), test (act x i j (value t)) is w = 0) :
    test (raiseSym x i j) is w = 0 := by
  let p := pTest (shear x i j) is
  have hd := pTest_bound _ (shear_bound x i j) is w
  have hz : p w = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero (p w) (value_inj r)
    · intro t
      change evalAt (pTest (shear x i j) is) (value t) w = 0
      rw [pTest_eval, shear_eval]
      exact h t
    · rw [Fintype.card_fin]
      exact Nat.lt_succ_of_le hd
  rw [← shear_term, ← pTest_term]
  exact show (p w).coeff 1 = 0 by simp [hz]


theorem miss_silent (x : Tensor g r) (k : ℕ) (h : Miss x k) : Silent x k := by
  induction k generalizing x with
  | zero =>
    intro is hi w hw
    have hi' : is = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hi)
    subst is
    exact h [] (by simp) w hw
  | succ k ih =>
    intro is hi w hw
    cases is with
    | nil => exact h [] (by simp) w hw
    | cons a is =>
      obtain ⟨i,j⟩ := a
      apply sample x i j is w
      intro t
      apply ih _ (miss_step x h i j t) is _ w hw
      exact Nat.le_of_succ_le_succ hi

theorem recover [NeZero g] (x : Tensor g r) (hx : Harmonic x) (hn : x ≠ 0) :
    ∃ s : List (Probe g r), s.length ≤ r ∧
      (∀ p ∈ s, ∀ u v : Letter g, (∑ k,
        (entry p.1 p.2.1 (value p.2.2) (e k) u * entry p.1 p.2.1 (value p.2.2) (f k) v -
         entry p.1 p.2.1 (value p.2.2) (f k) u * entry p.1 p.2.1 (value p.2.2) (e k) v))
          = form u v) ∧
      ∃ w : Word g r, height w = 0 ∧ query x s w ≠ 0 := by
  by_contra h
  apply hn
  apply separate x hx
  apply miss_silent x r
  intro s hs w hw
  by_contra hh
  exact h ⟨s, hs, fun _ _ u v => symplectic _ _ _ u v, w, hw, hh⟩

end
end NodeSlant

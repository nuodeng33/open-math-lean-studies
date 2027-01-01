import SeamKeys

namespace Seam

theorem bound_list (xs : List ℕ) : ∃ m, ∀ x ∈ xs, x ≤ m := by
  induction xs with
  | nil => exact ⟨0, fun _ h => by cases h⟩
  | cons z xs ih =>
    obtain ⟨m,hm⟩ := ih
    refine ⟨z+m,fun i hi => ?_⟩
    rcases List.mem_cons.mp hi with rfl | h
    · omega
    · have := hm i h
      omega

variable {l : Ledger} {S : ℕ → ℕ → Prop}
variable (h : Split l) (hS : Large S)
variable (ev : ∀ d m, S d m → d % 2 = 0 ∧ m % 2 = 0)
variable (b : Bridges l S)
include h hS ev b

theorem every_length {n : ℕ} (hn : 0 < n) (hp : Prior l n) (r : ℕ) :
    ∀ xs : List ℕ, xs.length = r → l n xs false := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro xs he
    cases r with
    | zero =>
      rw [List.length_eq_zero_iff.mp he]
      exact h.proj n
    | succ j =>
      obtain ⟨w,hw⟩ := bound_list xs
      obtain ⟨i,hi,h₀⟩ := extract h hn hp hS ev b xs.length w
      have old : ∀ ys : List ℕ, ys.length < j.succ → l n ys false :=
        fun ys hy => ih ys.length hy ys rfl
      have p := shape h hn hp j.succ old (2*i) xs [] (by simp [he])
        (fun a ha => Nat.le_trans (hw a ha) hi) (by simpa using h₀)
      simpa using p

/-- Descent of all degrees and all lengths. Every geometric ingredient is
explicitly supplied as a field of Split or a witness in Bridges. -/
theorem sparse_transfer (n : ℕ) : ∀ xs : List ℕ, l n xs false := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hz : n = 0
    · subst n
      exact h.points
    · intro xs
      exact every_length h hS ev b (n := n) (by omega) ih xs.length xs rfl

end Seam

import FiniteRows

/-! Finite triangular descent with an explicit terminal check. -/
namespace RelativeDescent
variable {V : Type*} [AddCommGroup V] {r : ℕ}

/-- In geometry the last condition is obtained by injection into the ambient
top cohomology. Its proof from the dual relation follows in the next file. -/
structure Initial (L : Layers V r) (x : ℕ → V) : Prop where
  degrees : ∀ k, 1 ≤ k → k ≤ r+2 → L.inRow 0 k (x k)
  closed : ∀ k, 1 ≤ k → k ≤ r+2 → L.c (x k) = 0
  first : ∀ k, 1 ≤ k → k+1 ≤ r+2 →
    ∃ z, L.inRow 1 k z ∧ L.c z = L.step x k

/-- All slots not used in the triangle remain unconstrained. -/
structure Partial (L : Layers V r) (x : ℕ → V) (z : ℕ → ℕ → V) (b : ℕ) : Prop where
  origin : z 0 = x
  degrees : ∀ p k, p ≤ b → 1 ≤ k → k+p ≤ r+2 → L.inRow p k (z p k)
  solved : ∀ p k, p < b → 1 ≤ k → k+p+1 ≤ r+2 → L.c (z (p+1) k) = L.step (z p) k

namespace Layers
variable (L : Layers V r) (x : ℕ → V)

theorem addRow (init : Initial L x) (b : ℕ) (hb : b < r)
    (z : ℕ → ℕ → V) (old : Partial L x z b) :
    ∃ w, Partial L x w (b+1) := by
  have can : ∀ k, ∃ y, 1 ≤ k → k+b+1 ≤ r+2 →
      L.inRow (b+1) k y ∧ L.c y = L.step (z b) k := by
    intro k
    by_cases good : 1 ≤ k ∧ k+b+1 ≤ r+2
    · obtain ⟨hk, hlen⟩ := good
      have ex : ∃ y, L.inRow (b+1) k y ∧ L.c y = L.step (z b) k := by
        cases b with
        | zero => rw [old.origin]; exact init.first k hk hlen
        | succ p =>
          apply L.lowerExact _ _ _ (by omega) hb hk hlen
          · exact L.stepFiltration _ _ _ hk hlen
              (old.degrees _ _ le_rfl hk (by omega))
              (old.degrees _ _ le_rfl (by omega) (by omega))
          · exact L.cycles (z p) _ k (old.solved p k (by omega) hk (by omega))
              (old.solved p (k+1) (by omega) (by omega) (by omega))
      obtain ⟨y, hy⟩ := ex
      exact ⟨y, fun _ _ ↦ hy⟩
    · exact ⟨0, fun h h' ↦ (good ⟨h,h'⟩).elim⟩
  let y := fun k ↦ Classical.choose (can k)
  let w := fun p ↦ if p = b+1 then y else z p
  refine ⟨w, ?_, ?_, ?_⟩
  · simp [w, old.origin]
  · intro p k hp hk hlen
    by_cases he : p = b+1
    · subst p
      simp only [w, ite_eq_left rfl]
      exact (Classical.choose_spec (can k) hk (by omega)).1
    · simp only [w, ite_eq_right he]
      exact old.degrees p k (by omega) hk hlen
  · intro p k hp hk hlen
    have hne : p ≠ b+1 := by omega
    by_cases he : p = b
    · subst p
      simp only [w, ite_eq_left rfl, ite_eq_right hne]
      exact (Classical.choose_spec (can k) hk hlen).2
    · have hne' : p+1 ≠ b+1 := by omega
      simp only [w, ite_eq_right hne, ite_eq_right hne']
      exact old.solved p k (by omega) hk hlen

theorem construct (init : Initial L x) (b : ℕ) (hb : b ≤ r) :
    ∃ z, Partial L x z b := by
  induction b with
  | zero =>
    refine ⟨fun _ ↦ x, rfl, ?_, ?_⟩
    · intro p k hp hk hlen
      obtain rfl : p = 0 := by omega
      exact init.degrees k hk hlen
    · intro p k hp
      omega
  | succ b ih =>
    obtain ⟨z, hz⟩ := ih (by omega)
    exact L.addRow x init b hb _ hz

theorem terminal (pos : 1 ≤ r) (z : ℕ → ℕ → V) (sol : Partial L x z r) :
    L.step (z r) 1 = 0 := by
  apply L.degreeZero
  · exact L.stepFiltration r 1 _ le_rfl (by omega)
      (sol.degrees _ _ le_rfl le_rfl (by omega))
      (sol.degrees _ _ le_rfl (by omega) (by omega))
  · obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
    subst r
    exact L.cycles (z p) _ 1 (sol.solved p _ (by omega) (by omega) (by omega))
      (sol.solved p _ (by omega) (by omega) (by omega))

end Layers
end RelativeDescent

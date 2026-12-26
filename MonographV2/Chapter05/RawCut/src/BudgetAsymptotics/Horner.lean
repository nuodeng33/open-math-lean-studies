module

public import BudgetAsymptotics.Gates

@[expose] public section

namespace MultiplicationBudget.BudgetAsymptotics.Circuit
open Polynomial
noncomputable section

variable {R : Type*} [CommRing R] [Nontrivial R]
variable {n k r : ℕ} {ε : R} {p y : R[X]} {V : Register R}

theorem powers (k : ℕ) (hr : k+1 ≤ r)
    (rest : ∀ W : Register R, (∀ f : R[X], f.natDegree ≤ k+1 → f ∈ W) →
      Schedule r ε W n y) :
    Schedule r ε (start R) (n+k) y := by
  have repr (W : Register R) (h : ∀ i ≤ k+1, X^i ∈ W) (f : R[X]) (hf : f.natDegree ≤ k+1) :
      f ∈ W := by
    rw [f.as_sum_range_C_mul_X_pow' (by omega : f.natDegree < k+2)]
    refine W.sum_mem fun j hj => ?_
    rw [←smul_eq_C_mul]
    exact W.smul_mem _ (h j (by have := Finset.mem_range.mp hj; omega))
  suffices h : ∀ (k' n' : ℕ), k'+1 ≤ r →
      (∀ W : Register R, (∀ i ≤ k'+1, X^i ∈ W) → Schedule r ε W n' y) →
      Schedule r ε (start R) (n'+k') y from
    h k n hr (fun W hW => rest W (repr W hW))
  intro k'
  induction k' with
  | zero =>
    intro n' _ h
    apply h
    intro i hi
    interval_cases i <;> apply Submodule.subset_span <;> simp
  | succ j ih =>
    intro n' hr' h
    rw [show n'+(j+1) = n'+1+j by omega]
    apply ih _ (by omega)
    intro W hw
    have hx : X ∈ W := by simpa using hw 1 (by omega)
    apply Schedule.gate (hw (j+1) le_rfl) hx
    · rw [←pow_succ,natDegree_X_pow]
      exact hr'
    apply h
    intro i hi
    by_cases low : i ≤ j+1
    · exact old_mem (hw i low)
    rw [show i=j+1+1 by omega,pow_succ]
    exact new_mem _ _

/-- Horner with blocks of k coefficients, retaining X^k and the initial powers. -/
theorem blocks (b : ℕ) (hk : 0 < k) (hp : p.natDegree ≤ (b+1)*k)
    (hr : (b+1)*k ≤ r) (hV : ∀ f : R[X], f.natDegree ≤ k → f ∈ V)
    (rest : ∀ W : Register R, V ≤ W → p ∈ W → Schedule r ε W n y) :
    Schedule r ε V (n+b) y := by
  induction b generalizing n p with
  | zero =>
    exact rest V le_rfl (hV p (by simpa using hp))
  | succ b ih =>
    have hq : (p /ₘ X^k).natDegree ≤ (b+1)*k := by
      rw [natDegree_divByMonic p (monic_X_pow k),natDegree_X_pow]
      rw [Nat.succ_mul] at hp
      omega
    have hrem := hV (p %ₘ X^k) (by
      simpa only [natDegree_X_pow] using natDegree_modByMonic_le p (monic_X_pow k))
    rw [show n+(b+1) = n+1+b by omega]
    apply ih hq (by rw [Nat.succ_mul] at hr; omega)
    intro W incl hW
    apply Schedule.gate (incl (hV (X^k) (by simp))) hW
    · apply (natDegree_mul_le ..).trans
      rw [natDegree_X_pow]
      rw [Nat.succ_mul] at hr
      omega
    apply rest _ (incl.trans le_sup_left)
    have h := (adjoin W (X^k * (p /ₘ X^k))).add_mem (old_mem (incl hrem)) (new_mem _ _)
    rwa [modByMonic_add_div] at h

theorem rectangular {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hp : p.natDegree ≤ l*k) (ε : R) :
    Schedule (l*k) ε (start R) (l-1+(k-1)) p := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  apply powers k (by rw [Nat.succ_mul]; omega)
  intro W hw
  simpa only [Nat.zero_add,Nat.succ_sub_one] using blocks (n := 0) (ε := ε) l hk hp le_rfl hw (fun _ _ h => .finish h)

end
end MultiplicationBudget.BudgetAsymptotics.Circuit

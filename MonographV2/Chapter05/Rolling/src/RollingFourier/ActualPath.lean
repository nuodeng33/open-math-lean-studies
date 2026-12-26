module
public import RollingFourier.ActualGate

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset CutRanks Variations Specialization ProjectiveSections LocalFlags
noncomputable section
variable {K : Type} [Field K] [CharZero K]

/-- One actual transition certificate. The gate plan comes from the
true specialized prefix before a trial is drawn, and its resulting
actual state is recorded after either accepted sampling or ordinary
fallback. -/
def ActualTransition (P : Route K) (i : ℕ) (D E : Finset ℕ) (trial : Bool) (x y : ℕ) : Prop :=
  ∃ g : GatePlan P i D, D ⊆ E ∧ State P (i+1) E ∧
    (trial = true ∧ x ∈ g.F ∧ y ∈ g.G x → x+y ∈ E) ∧
    (¬ (trial = true ∧ x ∈ g.F ∧ y ∈ g.G x) → E = insert g.z D)

/-- Actual projective extension along a finite sequence of choices,
without requiring in advance that future pairs are permissible.
The policy can depend on the current recorded pivot set. Intervening
ordinary gates are represented by trial=false. -/
theorem actual_finite_path {P : Route K} {D : Finset ℕ} {p n bound : ℕ}
    (valid : P.Valid bound n) (state : State P p D)
    (policy : ℕ → Finset ℕ → Bool × ℕ × ℕ) (m : ℕ) (hm : p+m ≤ n) :
    ∃ S : ℕ → Finset ℕ, S 0 = D ∧
      (∀ i ≤ m, State P (p+i) (S i)) ∧
      (∀ i < m, ActualTransition P (p+i) (S i) (S (i+1))
        (policy i (S i)).1 (policy i (S i)).2.1 (policy i (S i)).2.2) := by
  classical
  induction m with
  | zero =>
    refine ⟨fun _ => D,rfl,?_,?_⟩
    · intro i hi
      have h : i = 0 := by omega
      simpa [h] using state
    · intro i hi
      omega
  | succ m ih =>
    obtain ⟨S,hS0,hstate,htrans⟩ := ih (by omega)
    have hs := hstate m le_rfl
    let g := choose_gate_plan valid (by omega : p+m < n) hs
    obtain ⟨E,hinc,hE,hgood,hbad⟩ :=
      gate_plan_step g (policy m (S m)).1 (policy m (S m)).2.1 (policy m (S m)).2.2
    let U := fun i => if i=m+1 then E else S i
    have heq (i : ℕ) (hi : i ≤ m) : U i = S i := by
      simp [U,show i ≠ m+1 by omega]
    have hnew : U (m+1) = E := by simp [U]
    refine ⟨U, (heq 0 (Nat.zero_le _)).trans hS0,?_,?_⟩
    · intro i hi
      by_cases h : i = m+1
      · rw [h,hnew]
        simpa [Nat.add_assoc] using hE
      · rw [heq i (by omega)]
        exact hstate i (by omega)
    · intro i hi
      by_cases h : i=m
      · subst i
        rw [heq m le_rfl,hnew]
        exact ⟨g,hinc,hE,hgood,hbad⟩
      · rw [heq i (by omega),heq (i+1) (by omega)]
        exact htrans i (by omega)

end
end MultiplicationBudget.RollingFourier

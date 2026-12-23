module

public import KhanSieve.Sweep

/-! Determine all four leading degrees and all six cost floors after the first three nonredundant gates. -/
@[expose] public section
namespace MultiplicationBudget.KhanSieve
open Polynomial BudgetAsymptotics.Circuit ReverseBounds KhanBounds
noncomputable section

def Seed (D : Finset ℕ) (e : ℕ) :=
  (D = {8,4,2,1,0} ∧ 2 ≤ e) ∨
  (D = {6,4,2,1,0} ∧ 3 ≤ e) ∨
  (D = {5,4,2,1,0} ∧ 4 ≤ e) ∨
  (D = {6,3,2,1,0} ∧ 4 ≤ e) ∨
  (D = {5,3,2,1,0} ∧ 5 ≤ e) ∨
  (D = {4,3,2,1,0} ∧ 5 ≤ e)

instance (D : Finset ℕ) (e : ℕ) : Decidable (Seed D e) := by unfold Seed;infer_instance

def baseCheck : ℕ → ℕ → Finset ℕ → ℕ → Bool
  | 0, _, D, e => decide (Seed D e)
  | i+1, n, D, e => decide (∀ a ∈ D, ∀ b ∈ D, 0 < b → b ≤ a →
      ∀ z ∈ candidates D a b, z ∉ D →
        baseCheck i (n+1) (insert z D) (e+fee D n a b z) = true)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem base_checked : baseCheck 3 0 {0,1} 0 = true := by decide +kernel

variable {D : Finset ℕ} {a b z x y u v r k n e m h t : ℕ}

lemma initial_checks (tr : Track D k e) (hk : k ≤ 3) : baseCheck (3-k) k D e = true := by
  induction tr with
  | start => exact base_checked
  | @step D n e a b z tr ok ih =>
    have prior := ih (by omega)
    rw [show 3-n=3-(n+1)+1 by omega,baseCheck] at prior
    exact of_decide_eq_true prior a ok.left b ok.right ok.pos ok.ord z ok.candidate ok.fresh

theorem after_three (tr : Track D 3 e) : Seed D e := by
  have h := initial_checks tr le_rfl
  rw [show 3-3=0 by rfl,baseCheck] at h
  exact of_decide_eq_true h

lemma shape0 : Shape {8,4,2,1,0} ⟨8,4,2,1⟩ := by
  constructor <;> decide

lemma shape1 : Shape {6,4,2,1,0} ⟨6,4,2,1⟩ := by
  constructor <;> decide

lemma shape2 : Shape {5,4,2,1,0} ⟨5,4,2,1⟩ := by
  constructor <;> decide

lemma shape3 : Shape {6,3,2,1,0} ⟨6,3,2,1⟩ := by
  constructor <;> decide

lemma shape4 : Shape {5,3,2,1,0} ⟨5,3,2,1⟩ := by
  constructor <;> decide

lemma shape5 : Shape {4,3,2,1,0} ⟨4,3,2,1⟩ := by
  constructor <;> decide

end
end MultiplicationBudget.KhanSieve

module

public import Pools.Cylinder

@[expose] public section
namespace MultiplicationBudget.Pools
open Packing Finset
open scoped BigOperators
noncomputable section

variable {Ω J A : Type} [Fintype Ω] [DecidableEq J] [DecidableEq A]
  [Fintype A] [Nonempty A] {b : ℝ}

def factor (A : Type) [Fintype A] (b : ℝ) := b/(Fintype.card A:ℝ)

def Controlled {Ω T J A : Type} [Fintype Ω] [Fintype T] [Fintype A] (S : Finset J)
    (π : T → Ω) (q : T → J → A) (b : ℝ) :=
  ∀ R ⊆ S, ∀ g : J → A, ∀ w : Ω → ℝ, (∀ x, 0 ≤ w x) →
    (𝔼 t, cylinder R (q t) g (w (π t))) ≤ factor A b ^ R.card * (𝔼 x, w x)

def Sample {Ω J A : Type} [Fintype Ω] [Fintype A]
    (valid : Finset J → Ω → (J → A) → Prop) (b : ℝ) (S : Finset J) : Prop :=
  ∃ (T : Type) (_ : Fintype T) (_ : Nonempty T) (π : T → Ω) (q : T → J → A),
    (∀ t, valid S (π t) (q t)) ∧ Controlled S π q b

variable {T : Type} [Fintype T] {S R : Finset J}
  {π : T → Ω} {q : T → J → A} {j : J}

omit [Fintype Ω] [Fintype T] in
lemma bound_new (W : T → Finset A) (ok : ∀ t, Sufficient A (W t) b)
    (π : T → Ω) (q : T → J → A) (g : J → A) (w : Ω → ℝ) (pos : ∀ x, 0 ≤ w x)
    (hj : j ∈ R) (t : T) :
    (𝔼 a : W t, cylinder R (Function.update (q t) j a.val) g (w (π t))) ≤
      factor A b * cylinder (R.erase j) (q t) g (w (π t)) := by
  simp_rw [cylinder_hit hj]
  rw [←Finset.expect_mul]
  exact mul_le_mul_of_nonneg_right ((ok t).single _) (cylinder_pos _ _ _ (pos _))

theorem mean_step (hb : 0 ≤ b) (h : Controlled S π q b)
    (W : T → Finset A) (ok : ∀ t, Sufficient A (W t) b)
    (sub : R ⊆ insert j S) (g : J → A) (w : Ω → ℝ) (pos : ∀ x, 0 ≤ w x) :
    (𝔼 t, 𝔼 a : W t, cylinder R (Function.update (q t) j a.val) g (w (π t))) ≤
      factor A b ^ R.card * (𝔼 x, w x) := by
  have old : R.erase j ⊆ S := fun k hk => (Finset.mem_insert.mp
    (sub (Finset.mem_erase.mp hk).2)).resolve_left (Finset.mem_erase.mp hk).1
  have prev := h _ old g w pos
  by_cases hj : j ∈ R
  · apply (avg_mono (bound_new W ok π q g w pos hj)).trans
    rw [←Finset.mul_expect]
    have pa : 0 ≤ factor A b := by unfold factor;positivity
    refine (mul_le_mul_of_nonneg_left prev pa).trans_eq ?_
    rw [←mul_assoc,←pow_succ',card_erase_add_one hj]
  have ne (t : T) : Nonempty ↥(W t) := (ok t).nonempty.to_subtype
  simp_rw [cylinder_skip hj]
  have eq (t : T) : (𝔼 _a : W t, cylinder (R.erase j) (q t) g (w (π t))) =
      cylinder (R.erase j) (q t) g (w (π t)) := by
    let _ := ne t
    exact Fintype.expect_const _
  simp_rw [eq]
  rw [erase_eq_of_notMem hj] at prev ⊢
  exact prev

end
end MultiplicationBudget.Pools

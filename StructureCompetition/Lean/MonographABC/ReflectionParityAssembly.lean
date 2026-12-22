module

public import Mathlib.Tactic
public import Mathlib.GroupTheory.Perm.Cycle.Type

@[expose] public section

/-!
Migrated from ebd7f53001554bc0566b20fc881f3adabeaf2797
MultiplicationBudget/degree32/synthesis/ReflectionParityAssembly.lean.
The hypotheses of assemble are arithmetic inputs, not geometric conclusions.
-/

namespace MF25.ReflectionParityAssembly

/-- Transfer parity through two reductions, then through the three count decompositions. -/
theorem assemble (N d0 d00 I1 I2 finite H w r b : ℕ)
    (h1 : N % 2 = (d0 + I1) % 2) (h2 : d0 % 2 = (d00 + I2) % 2)
    (hd : Even d00) (hi1 : Even I1) (hi2 : Even I2)
    (hn : N = finite + H) (hf : Odd finite) (hw : N = 9 + w)
    (hr : H = r + b) (hb : Odd b) :
    Even d0 ∧ Even N ∧ Even r ∧ Odd H ∧ Odd w := by
  simp only [Nat.even_iff, Nat.odd_iff] at hd hi1 hi2 hf hb ⊢
  omega

open scoped Classical
variable {α : Type*} [Fintype α]

/-- An involution has only one- and two-element orbits, so its fixed-point
count and the total count have the same parity. -/
theorem fixed_parity (σ : Function.End α) (hσ : Function.Involutive σ) :
    Fintype.card α % 2 = Fintype.card (Function.fixedPoints σ) % 2 := by
  have hpow : σ ^ (2 ^ (1 : ℕ) : ℕ) = 1 := by
    rw [pow_one, sq]
    funext x
    exact hσ x
  exact Equiv.Perm.card_fixedPoints_modEq (p := 2) (n := 1) hpow

/-- For a finite complex fiber modeled by α, real points are precisely
the fixed points of the given conjugation. Counts refer to distinct points. -/
theorem real_count_ge_ten (σ : Function.End α) (hσ : Function.Involutive σ)
    (he : Even (Fintype.card α)) (h9 : 9 ≤ Fintype.card (Function.fixedPoints σ)) :
    10 ≤ Fintype.card (Function.fixedPoints σ) := by
  have hp := fixed_parity σ hσ
  rw [Nat.even_iff] at he
  omega

#print axioms assemble
#print axioms fixed_parity
#print axioms real_count_ge_ten

end MF25.ReflectionParityAssembly

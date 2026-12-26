module

public import ReflectionB.Conjugation

/-! Ordinary labels determine the parity of the real fiber with no quotient or multiplicity. -/
@[expose] public section
namespace MultiplicationBudget.ReflectionB
open OrderedB MvPolynomial
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 2000000

variable {x : Slots ℝ}

def incl : ℝ →ₐ[ℚ] ℂ :=
  { Complex.ofRealHom with
    commutes' := fun r => DFunLike.congr_fun (Subsingleton.elim
        (Complex.ofRealHom.comp (algebraMap ℚ ℝ)) (algebraMap ℚ ℂ)) r }

theorem complex_independent (h : AlgebraicIndependent ℚ x) : AlgebraicIndependent ℚ (up x) :=
  h.map (f := incl) incl.injective.injOn

theorem from_geometric (hf : Finite (Fiber (up x))) (he : Nat.card (Fiber (up x)) = N) :
    Finite (Fiber (up x)) ∧ Finite (Fiber x) ∧ Nat.card (Fiber (up x)) = N ∧
    Nat.card (Fiber x) % 2 = N % 2 := by
  classical
  let _ := Fintype.ofFinite (Fiber (up x))
  have hp : (conjFiber x)^[2^1] = id := by
    funext y
    exact conjugate_twice x y
  have hc := Equiv.Perm.card_fixedPoints_modEq hp
  change Fintype.card (Fiber (up x)) % 2 =
    Fintype.card (Function.fixedPoints (conjFiber x)) % 2 at hc
  have hr := Finite.of_injective _ (descent_bijective x).1
  refine ⟨hf,hr,he,?_⟩
  rw [← he,Nat.card_congr (Equiv.ofBijective _ (descent_bijective x)),
    Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact hc.symm

theorem actual_counts (h : AlgebraicIndependent ℚ x) :
    Finite (Fiber (up x)) ∧ Finite (Fiber x) ∧ Nat.card (Fiber (up x)) = N ∧
    Nat.card (Fiber x) % 2 = N % 2 :=
  (geometric (complex_independent h)).elim from_geometric

theorem real_even_iff (h : AlgebraicIndependent ℚ x) :
    Even (Nat.card (Fiber x)) ↔ Even N := by
  simp only [Nat.even_iff, (actual_counts h).2.2.2]

theorem next_real (h : AlgebraicIndependent ℚ x) (he : Even N)
    (nine : 9 ≤ Nat.card (Fiber x)) : 10 ≤ Nat.card (Fiber x) := by
  have := Nat.even_iff.mp ((real_even_iff h).mpr he)
  omega

end
end MultiplicationBudget.ReflectionB

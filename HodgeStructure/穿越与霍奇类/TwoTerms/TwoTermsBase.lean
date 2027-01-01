import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

namespace TwoTerms

open Polynomial

variable {A : Type*} [Ring A] [Algebra ℚ A]

def Bound (d : ℕ) (f : ℚ → A) : Prop :=
  ∀ l : A →ₗ[ℚ] ℚ, ∃ p : ℚ[X], p.natDegree ≤ d ∧ ∀ t, p.eval t = l (f t)

theorem fixed (a : A) (d : ℕ) : Bound d (fun _ => a) := by
  intro l
  exact ⟨C (l a),by simp,fun _ => eval_C⟩

theorem increase {f : ℚ → A} {d e : ℕ} (h : Bound d f) (he : d ≤ e) : Bound e f := by
  intro l
  obtain ⟨p,hp,ev⟩ := h l
  exact ⟨p,hp.trans he,ev⟩

end TwoTerms

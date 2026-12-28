module

public import LogRank.ShiftDrop
public import Mathlib.Algebra.Field.ZMod

/-! Tables with binary polynomial rows have a common adaptive difference tree. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Translates

open Finset Matrix Module LogRankConjecture
open scoped Classical
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I] {k h d : ℕ}


theorem addition [AddGroup Y] : Uniform (fun t y : Y => y+t) := by
  intro y w
  have hs := Equiv.sum_comp (Equiv.addLeft y) w
  exact congrArg (fun u => (Fintype.card Y:ℝ)*u) hs

def value (b : Bool) : ZMod 2 := if b then 1 else 0

theorem value_xor (a b : Bool) : value (xor a b) = value b - value a := by
  cases a <;> cases b <;> decide

theorem value_injective : Function.Injective value := by
  intro a b
  cases a <;> cases b <;> decide

variable {σ : Type} {f : X → (σ → ZMod 2) → Bool}

/-- Each row is evaluated on the full binary cube. The polynomial can vary with the row. -/
def PolynomialRows (d : ℕ) (f : X → (σ → ZMod 2) → Bool) : Prop :=
  ∀ x, ∃ p : MvPolynomial σ (ZMod 2), p.totalDegree ≤ d ∧
    ∀ z, MvPolynomial.eval z p = value (f x z)

omit [Fintype X] in
theorem reduce_degree (hf : PolynomialRows (d+1) f) (v : σ → ZMod 2) :
    PolynomialRows d (change (fun y => y+v) f) := by
  intro x
  obtain ⟨p,hp,he⟩ := hf x
  obtain ⟨q,hq,heq⟩ := poly_difference v p
  refine ⟨q,?_,?_⟩
  · rcases hq with rfl|hq
    · simp
    omega
  intro z
  rw [heq,he,he,change,value_xor]

omit [Fintype X] in
theorem polynomial_order [Fintype σ] (hf : PolynomialRows d f) : Order d f := by
  induction d generalizing f with
  | zero =>
    apply Order.zero
    intro x y z
    obtain ⟨p,hp,he⟩ := hf x
    have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hp)
    apply value_injective
    rw [← he,← he,hc,MvPolynomial.eval_C,MvPolynomial.eval_C]
  | succ d ih =>
    exact Order.step _ addition (fun v => ih (reduce_degree hf v))

end LogRank.Translates

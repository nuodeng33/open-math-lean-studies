module

public import ReverseBounds.Apply
public import ReverseBounds.Point

@[expose] public section

namespace MultiplicationBudget.ReverseBounds
open Polynomial
noncomputable section

open BudgetAsymptotics.Circuit

open AlgebraicBoundary

variable {m r b : ℕ}

/-- The raw degree cap b is independent of the exact target degree r. -/
def attainable (b m r : ℕ) : Set (Fin (r+1) → ℝ) :=
  {v | v (Fin.last r) ≠ 0 ∧ ∃ p : ℝ[X], ∃ n ≤ m, Capped b (inputs ℝ) n p ∧
      p.natDegree = r ∧ ∀ j : Fin (r+1), v j = p.coeff j.val}

theorem attainable_auto (m r : ℕ) : attainable (2^m) m r = exactOutputs m r := by
  apply Set.ext
  intro v
  constructor
  · rintro ⟨lead,p,n,hn,run,hd,he⟩
    exact ⟨lead,p,n,hn,run.computes,hd,he⟩
  rintro ⟨lead,p,n,hn,run,hd,he⟩
  exact ⟨lead,p,m,le_rfl,cap_by_budget run hn,hd,he⟩

def IndependentPoint (b m r : ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : CharZero K) (p : K[X]), Capped b (inputs K) m p ∧
    p.natDegree = r ∧ AlgebraicIndependent ℚ (fun j : Fin (r+1) => p.coeff j.val)

theorem point_of_no_relation
    (h : ∀ q : MvPolynomial (Fin (r+1)) ℚ,
      (∀ v ∈ attainable b m r, MvPolynomial.aeval v q = 0) → q = 0) :
    IndependentPoint b m r := by
  let ι := ↥(attainable b m r)
  let x := fun i : ι => i.val
  have hi := independent_functions x (fun q g => h q (fun v hv => g ⟨v,hv⟩))
  obtain ⟨K,hfield,hzero,φ,hφ⟩ := independent_field hi
  choose p n hn hp hd he using fun i : ι => i.property.2
  obtain ⟨P,hP,ht⟩ := (realizes_inputs φ).specialize
    (p := p) (fun i => pad (hp i) (hn i))
  have hit : AlgebraicIndependent ℚ (fun j : Fin (r+1) => P.coeff j.val) := by
    have aux (j : Fin (r+1)) : P.coeff j.val = φ (fun i : ι => x i j) := by
      rw [ht]
      exact congrArg φ (funext fun i => (he i j).symm)
    rwa [funext aux]
  have hl : P.coeff r ≠ 0 := hit.ne_zero (Fin.last r)
  exact ⟨K,hfield,hzero,P,hP,le_antisymm (ht.degree (fun i => (hd i).le))
    (le_natDegree_of_ne_zero hl),hit⟩

theorem point_of_noIdentity (h : NoIdentity m r) : IndependentPoint (2^m) m r := by
  apply point_of_no_relation
  rw [attainable_auto]
  exact h

theorem point_of_dense (h : DenseAt m r) : IndependentPoint (2^m) m r :=
  point_of_noIdentity (of_dense h)

theorem point_at_D (m : ℕ) : IndependentPoint (2^m) m (D m) :=
  point_of_noIdentity (D_greatest m).1

end
end MultiplicationBudget.ReverseBounds

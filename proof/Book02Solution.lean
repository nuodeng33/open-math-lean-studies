module

public import FixedA
public import Ch2SignedEndToEnd
public import MeanPairNorms

@[expose] public section
set_option maxRecDepth 48000
set_option maxHeartbeats 4800000

namespace MultiplicationBudget.Book02
open AQuadric AQuadricParam AQuadricTransfer AQuadricResultant ARealIndexLocal
open FixedA
open scoped BigOperators
noncomputable section

/-- One rational principal open simultaneously certifies the general
count, the fixed positive triple slices, the real index formulas, the
saddle bounds, and a sharp sample of discriminant minus eight. -/
theorem uniform_high_equations :
    ∃ P : Parameters, P ≠ 0 ∧
      (∀ d : Input ℝ, specialize d P ≠ 0 → Conclusions d) ∧
      (∀ d : Input ℂ, specialize d P ≠ 0 →
        Nat.card {p : ℂ × ℂ × ℂ // d.stationary p.1 p.2.1 p.2.2} = 22 ∧
        Nat.card {p : Point ℂ // d.system p} = 22) ∧
      (∃ G : MvPolynomial (Fin 3) ℝ, FixedA.General G ∧
        ∀ x ∈ Good G, ∃ Q : MvPolynomial Remaining ℝ, Q ≠ 0 ∧
          IsOpen {y | MvPolynomial.eval y Q ≠ 0} ∧ Dense {y | MvPolynomial.eval y Q ≠ 0} ∧
          ∀ y : Remaining → ℝ, MvPolynomial.eval y Q ≠ 0 →
            (∃ d : Input ℝ, value d = Sum.elim x y ∧ d.κ = x 0 ∧ d.a = x 1 ∧ d.b = x 2) ∧
            ∀ d : Input ℝ, value d = Sum.elim x y →
              0 < d.κ ∧ specialize d P ≠ 0 ∧ Conclusions d) ∧
      (sampleInput ℝ).disc = -8 ∧ specialize (sampleInput ℝ) P ≠ 0 ∧
      (∃ hfin : {p : ℝ × ℝ × ℝ | (sampleInput ℝ).stationary p.1 p.2.1 p.2.2}.Finite,
        hfin.toFinset.card = 2 ∧
        ∀ p ∈ hfin.toFinset, (sampleInput ℝ).hessian p.1 p.2.2 < 0) ∧
      (∀ sg : ℝ, sg ^ 2 = 1 →
        ∃ hfin : (diskSaddleSet (sampleInput ℝ) sg).Finite, hfin.toFinset.card = 1) ∧
      (∀ sg : ℝ, sg ^ 2 = 1 →
        ∃ hfin : (diskStationarySet (sampleInput ℝ) sg).Finite, hfin.toFinset.card = 1) := by
  exact ⟨AResultant.Generic.actualFullOpen, AResultant.Generic.actualFullOpen_ne,
    on_actual_open, fun d h => ⟨Ch2AffineStationaryCount.affine_stationary_count d h,
      AResultant.Generic.actualFullOpen_count d h⟩, fixed_triple, sample_negative_disc_sharp⟩

/-- The two original rational samples have 22 complex solutions each.
Each sum is over a complete enumeration, with no multiplicities. -/
theorem signed_rational_examples :
    ((Ch2Signed3.inp ℝ).disc = (140499 : ℝ) ∧
      Nat.card Ch2Signed3.statSet = 6 ∧
      (∃ e : Fin 6 ≃ Ch2Signed3.statSet,
        (∑ i : Fin 6, hessianSign (Ch2Signed3.inp ℝ) (e i).val) = (-4 : ℤ) ∧
        (∑ i : Fin 6, hessianSign (Ch2Signed3.inp ℝ) (e i).val *
          (if 0 < (e i).val.1 then (1 : ℤ) else -1)) = 0) ∧
      Nat.card {x : Point ℂ // (Ch2Signed3.inp ℂ).system x} = 22) ∧
    ((Ch2Signed4.inp ℝ).disc = (-11228 : ℝ) ∧
      Nat.card Ch2Signed4.statSet = 2 ∧
      (∃ e : Fin 2 ≃ Ch2Signed4.statSet,
        (∑ i : Fin 2, hessianSign (Ch2Signed4.inp ℝ) (e i).val) = (-2 : ℤ) ∧
        (∑ i : Fin 2, hessianSign (Ch2Signed4.inp ℝ) (e i).val *
          (if 0 < (e i).val.1 then (1 : ℤ) else -1)) = 0) ∧
      Nat.card {x : Point ℂ // (Ch2Signed4.inp ℂ).system x} = 22) := by
  obtain ⟨⟨d₁,n₁,a₁,b₁,c₁⟩,⟨d₂,n₂,a₂,b₂,c₂⟩⟩ :=
    Ch2SignedEndToEnd.ch2_both_original_rational_samples
  exact ⟨⟨d₁,n₁,⟨Ch2Signed3.exactPoints,a₁,b₁⟩,c₁⟩,
         ⟨d₂,n₂,⟨Ch2Signed4.exactPoints,a₂,b₂⟩,c₂⟩⟩

end
end MultiplicationBudget.Book02

#print axioms MultiplicationBudget.FixedA.principal_open_dense
#print axioms MultiplicationBudget.FixedA.general_of_ne_zero
#print axioms MultiplicationBudget.FixedA.fixed_general
#print axioms MultiplicationBudget.FixedA.actual_labels
#print axioms MultiplicationBudget.Book02.uniform_high_equations
#print axioms MultiplicationBudget.Book02.signed_rational_examples
#print axioms MultiplicationBudget.MeanPair.change_norm_bound
#print axioms MultiplicationBudget.MeanPair.pair_estimate_in_coordinates
#print axioms MultiplicationBudget.MeanPair.pair_zero_in_coordinates
#print axioms MultiplicationBudget.MeanPair.mean_pair_fixed_norms

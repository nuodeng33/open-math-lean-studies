import Ch4.PolynomialAvoid
import Ch4.Maximum

/-! Chapter 4 §4.7, the comparison after Proposition 4.6. The exceptional
polynomial is supplied by the full circuit classification. -/
namespace MultiplicationBudget.JointDensity
open Set Metric BCScalar DropUnion
noncomputable section

theorem actual_full_cover :
    ∃ P : MvPolynomial (Fin 33) ℝ, P ≠ 0 ∧
      ∀ x ∈ closure fullOutputs, x ∈ closure exactOutputs ∨
        MvPolynomial.eval (avoidDecode x) P = 0 := by
  obtain ⟨P,hP,hcover⟩ := Classify32.cover_with_hypersurface
  let Z : Set Coefficients := {x | MvPolynomial.eval (avoidDecode x) P = 0}
  have hd : Continuous (avoidDecode (n:=33)) := encode.symm.continuous
  have hz : IsClosed Z := isClosed_eq ((MvPolynomial.continuous_eval P).comp hd) continuous_const
  have hs : fullOutputs ⊆ closure exactOutputs ∪ Z := by
    rintro _ ⟨v,hv,rfl⟩
    rcases hcover hv with hv' | he
    · exact Or.inl (subset_closure ⟨v,hv',rfl⟩)
    · exact Or.inr he
  exact ⟨P,hP,fun _ hx => closure_minimal hs (isClosed_closure.union hz) hx⟩

/-- The constant depends only on the degree of the exceptional polynomial
and the coefficient dimension. The two suprema use the same unit sphere. -/
theorem published_degree32_comparison :
    ∃ C : ℝ, 0 < C ∧
      worst (closure fullOutputs) ≤ worst (closure exactOutputs) ∧
      worst (closure exactOutputs) ≤ C * worst (closure fullOutputs) := by
  obtain ⟨P,hP,hcover⟩ := actual_full_cover
  obtain ⟨C,hC,hcomp⟩ := avoid_cone_comparison 33 P.totalDegree
  have h0 : (0 : Coefficients) ∈ closure exactOutputs := by
    rw [exact_closure]
    exact stable_charts.zero charts_nonempty
  have hs := closure_mono exact_subset_full
  refine ⟨C,hC,?_,?_⟩
  · apply worst_le
    intro x hx
    exact (infDist_le_infDist_of_subset hs ⟨0,h0⟩).trans (le_worst _ x hx)
  apply worst_le
  intro x hx
  exact hcomp (closure exactOutputs) (closure fullOutputs) P hP le_rfl h0 hs
    isClosed_closure (fun r _ _ hz => stable_full.all_scalars full_nonempty_set r hz)
    hcover _ (worst_nonneg _) (fun y hy => le_worst _ y (mem_shell.mpr hy))
    x (mem_shell.mp hx)

#print axioms actual_full_cover
#print axioms published_degree32_comparison
end
end MultiplicationBudget.JointDensity

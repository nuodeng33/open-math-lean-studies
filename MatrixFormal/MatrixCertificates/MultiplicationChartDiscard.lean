import MatrixCertificates.MultiplicationChartDimension

namespace MultiplicationBudget.Dimension
open MvPolynomial

theorem zero_of_vanish_on_open {r : ℕ} (P : MvPolynomial (Fin r) ℝ)
    {U : Set (Fin r → ℝ)} (opened : IsOpen U) (nonempty : U.Nonempty)
    (vanish : ∀ x ∈ U, eval x P = 0) : P=0 := by
  obtain ⟨x,hx⟩ := nonempty
  obtain ⟨radius,hr,ball⟩ := Metric.isOpen_iff.mp opened x hx
  apply MvPolynomial.funext_set (fun i : Fin r=>Metric.ball (x i) radius) _
  · intro y hy
    rw [map_zero]
    rw [← ball_pi x hr] at hy
    exact vanish y (ball hy)
  · intro i
    change (Metric.ball (x i) radius).Infinite
    rw [Real.ball_eq_Ioo]
    exact Set.Ioo_infinite (by linarith)

/-- Lower-dimensional constructible pieces do not help cover any open locus
by Euclidean closure when they lie in a proper polynomial zero set. -/
theorem discard_algebraic_pieces {r : ℕ} (P : MvPolynomial (Fin r) ℝ) (hp : P ≠ 0)
    (U A B : Set (Fin r → ℝ)) (hu : IsOpen U)
    (hb : ∀ x ∈ B, eval x P = 0) :
    U ⊆ closure (A ∪ B) ↔ U ⊆ closure A := by
  constructor
  · intro h x hx
    by_contra bad
    let O := U ∩ (closure A)ᶜ
    have opened : IsOpen O := hu.inter isClosed_closure.isOpen_compl
    have zero : ∀ y ∈ O, eval y P=0 := by
      intro y hy
      have e := h hy.1
      rw [closure_union] at e
      exact (closure_minimal hb (isClosed_eq (MvPolynomial.continuous_eval _) continuous_const))
        (e.resolve_left hy.2)
    exact hp (zero_of_vanish_on_open P opened ⟨x,hx,bad⟩ zero)
  · intro h; exact h.trans (closure_mono Set.subset_union_left)

end MultiplicationBudget.Dimension

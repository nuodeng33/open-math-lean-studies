module

public import ExactAnchor

@[expose] public section

/-! All target quantities are actual physical matrix coefficients. A
certificate supplies candidate rationals only; no generation algorithm or
claimed determinant value is trusted without the checked equalities. -/
open Filter Topology Matrix Polynomial
open scoped BigOperators ContDiff

namespace IE28

structure QuadrantCertificate (n : ℕ) where
  q : Fin (n+1) → ℚ
  s : ℚ
  w : Fin (n+2) → Fin n → ℚ
  R : Fin (n+2) → ℚ
  detCheck : ∀ j, checkAnchor (Fin.cons 1 (w j)) (j.val : ℚ) (R j)
  qCheck : (∀ i, 0 < q i) ∧ s ≠ 0 ∧ ∀ j,
    R j = s * (((j.val : ℚ)-1) * ∑ i, q i * (j.val : ℚ)^i.val)

noncomputable section

theorem quadrant_certificate_anchors {n : ℕ} (S : QuadrantCertificate n) (c : Fin (n+1) → ℝ) :
    ∀ j : Fin (n+2), ∃ w : Fin n → ℝ,
      (∀ l : Fin n, plusCoefficient (confluentOrdered (Fin.cons 1 w) j.val) (l.val+1) = 0) ∧
      plusCoefficient (confluentMatrix c (0, Fin.cons 1 w, j.val)) (n+1) =
        (S.s : ℝ) * (((X-1)*quotientPolynomial (fun i => (S.q i : ℝ))).eval (j.val : ℝ)) := by
  intro j
  have H : (fun i => ((Fin.cons 1 (S.w j) : Fin (n+1) → ℚ) i : ℝ)) =
      (Fin.cons 1 (fun i => (S.w j i : ℝ)) : Fin (n+1) → ℝ) := by
    funext i
    refine Fin.cases ?_ (fun k => ?_) i <;> simp
  obtain ⟨h0,hR⟩ := checked_anchor_coefficients _ _ _ (S.detCheck j)
  rw [H,Rat.cast_natCast] at h0 hR
  refine ⟨fun i => (S.w j i : ℝ),h0,?_⟩
  rw [confluent_coefficient_eq_ordered,hR]
  have hQ := congrArg (fun r : ℚ => (r : ℝ)) (S.qCheck.2.2 j)
  push_cast at hQ
  simpa [quotientPolynomial,Polynomial.eval_finsetSum] using hQ

theorem physical_far_rigidity_checked {n : ℕ} (hn : 0 < n) (S : QuadrantCertificate n)
    (c : Fin (n+1) → ℝ) (hc : Function.Injective c) (hc0 : c 0 = 0)
    (hminors : ∀ s : Set (Fin (n+1)), s.Nonempty → s ≠ Set.univ →
      principalMinor (ordinaryL c) s ≠ 0)
    (hold : ∀ p : Fin (n+1) → ℝ, (∀ i, 0 < p i) →
      (diagonal p * ordinaryL c).charpoly = X ^ Fintype.card (Fin (n+1)) → ∃ a, ∀ i, p i = a) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ d : Fin (n+1) → ℝ, ∀ e : ℝ,
      (∀ i, 0 < d i) → 0 < e →
      (diagonal (distantWeights d e) * ordinaryL (distantNodes c t)).charpoly =
        X ^ Fintype.card (Fin (n+1) ⊕ Unit) →
      (∀ i, d i = d 0) ∧ e = d 0 := by
  obtain ⟨g,h0,hg,hEq,hgraph⟩ := physical_far_implicit_graph c hc
  apply physical_far_rigidity_from_sign c hc g hgraph hminors hold
  apply actual_quadrant_from_anchors hn c hc hc0 g h0 hg hgraph
    (fun i => (S.q i : ℝ)) (S.s : ℝ)
  · exact_mod_cast S.qCheck.2.1
  · intro i
    exact_mod_cast (S.qCheck.1 i).le
  · exact_mod_cast S.qCheck.1 0
  · exact_mod_cast S.qCheck.1 (Fin.last n)
  · exact quadrant_certificate_anchors S c

#print axioms IE28.physical_far_rigidity_checked

end
end IE28

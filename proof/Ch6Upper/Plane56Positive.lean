module
public import Ch6Upper.Plane56Bridge
public import Ch6Upper.Plane56PosCertificate

@[expose] public section

/-! The first explicit 55-dimensional box. The radius is fixed in the
    target coordinates and applies also on the boundary of the closed box. -/
namespace Ch6Upper.Plane56
open Ch6Upper.Dyadic224 JetWords.LowPlane
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

theorem Pos.inverse_exists : ∃ ψ δ, ChartBranch Pos.point ψ δ :=
  inverse_branch Pos.point (by decide) Pos.rawInverse Pos.errors Pos.vectors
    Pos.errors_eq Pos.all_columns Pos.verified

theorem Pos.closed_inverse : ∃ ψ : VecN 55 → VecN 55,
    (∀ i : Fin 55, Controlled (fun x => ψ (target x) i)) ∧
    ∀ w : VecN 55, (∀ i, |w i - center i| ≤ 1/2^100) →
      closed Pos.point (ψ w) ∧ chart (ψ w) = w ∧ AnalyticAt ℝ ψ w ∧
      Function.Bijective (fderiv ℝ chart (ψ w)) ∧ inverseBound (ψ w) := by
  obtain ⟨ψ,δ,h⟩ := Pos.inverse_exists
  refine ⟨ψ,inverse_control h.toInverseData,?_⟩
  intro w hw
  have hi : ∀ i, |w i - center i| < δ := fun i => (hw i).trans_lt h.margin
  obtain ⟨e,ha,b⟩ := h.solves w hi
  exact ⟨h.stays w hi,e,ha,h.regular w hi,b⟩

#print axioms Pos.inverse_exists
#print axioms Pos.closed_inverse
end
end Ch6Upper.Plane56

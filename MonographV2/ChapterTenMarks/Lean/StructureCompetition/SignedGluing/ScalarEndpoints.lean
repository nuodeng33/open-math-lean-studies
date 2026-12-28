module

public import StructureCompetition.SignedGluing.RestoredOutput

/-!
# The moving marked output and the unmodified scalar target

SIGNED-GLUING.md §4. Include the possible loss of the leading pivot
in the comparison. In that case the lifted error is already at least
one and the origin of the closed cone gives the bound.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

theorem Witness.upper_at (d : Witness) (a : ℝ) :
    upper (packed (d.F+C a*d.G) d.P.H) = d.F+C a*d.G := by
  have hd := (shifted_leading d.standard.first d.standard.deg1 d.standard.deg2
    d.P.V.zero_mem a).2
  rw [add_zero] at hd
  exact upper_packed (hd.trans_le (by decide)) _

theorem Witness.initial_lift (d : Witness) :
    scalarLift (d.code,0,d.family) = (coefficients d.output,1) := by
  obtain ⟨hF,hG⟩ := recover_pair d.distinct d.F d.G
  have h₁ : liftF d.code d.family = d.F := by
    change recoverF d.s d.t (upper (packed (d.F+C d.s*d.G) d.P.H))
      (upper (packed (d.F+C d.t*d.G) d.P.H)) = d.F
    rw [d.upper_at,d.upper_at,hF]
  have h₂ : liftG d.code d.family = d.G := by
    change recoverG d.s d.t (upper (packed (d.F+C d.s*d.G) d.P.H))
      (upper (packed (d.F+C d.t*d.G) d.P.H)) = d.G
    rw [d.upper_at,d.upper_at,hG]
  simp only [scalarLift,h₁,h₂,d.old_zero,d.standard.topG,output]

theorem Witness.genuine_lift (d : Witness) {a : ℝ} {y : TestPair}
    (h : ∀ i, overPrefix (vary d.P a) (y i)) (hk : (scalarLift (d.code,a,y)).2 ≠ 0) :
    (scalarLift (d.code,a,y)).1 ∈ markedImage := by
  have hi := recovered_output d.distinct (over_upper (h false)) (over_upper (h true))
    hk (d.old_moved a)
  exact ⟨_,hi,rfl⟩

theorem lift_error {M : ℝ} (hM : 1 ≤ M) {x : Ambient} (hx : ‖x‖ ≤ M)
    {y : Ambient × ℝ} (hy : y.2 ≠ 0 → y.1 ∈ markedImage) :
    markedCost x ≤ M*dist (x,(1:ℝ)) y := by
  rw [Prod.dist_eq]
  by_cases h : y.2 = 0
  · apply (markedCost_norm x).trans (hx.trans _)
    apply le_mul_of_one_le_right (zero_le_one.trans hM)
    apply le_trans _ (le_max_right _ _)
    rw [h,dist_zero_right]
    exact norm_one.ge
  exact (Metric.infDist_le_dist_of_mem (subset_closure (hy h))).trans
    ((le_max_left _ _).trans (le_mul_of_one_le_left (by positivity) hM))

end
end StructureCompetition.SignedGluing

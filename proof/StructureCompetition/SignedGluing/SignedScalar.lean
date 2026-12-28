module

public import StructureCompetition.SignedGluing.ZeroLoss

/-!
# The signed penalty formula on the degree-forty-four cone

SIGNED-GLUING.md (7). The same positive, locally bounded weight
works for every target, nonzero output scale and input translation.
No exclusion of competing histories is required of the weak witness.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def signedCosts (v : Ambient) : Set ℝ :=
  {r | ∃ (d : Witness) (a t : ℝ), a ≠ 0 ∧
    dist v (coefficients (changeOutput a t d.output)) +
      ‖outputLinear a t‖ * weight d.code *
        rate (residue d.P) (epsilon d.family) = r}

theorem signed_free (v : Ambient) {x : Ambient} (hx : x ∈ guardedImage) :
    dist v x ∈ signedCosts v := by
  obtain ⟨d,a,t,ha,he,rfl⟩ := guarded_free hx
  refine ⟨d,a,t,ha,?_⟩
  rw [exact_zero he,rate_zero,mul_zero,add_zero]

theorem signed_lower (v : Ambient) : markedCost v ∈ lowerBounds (signedCosts v) := by
  rintro _ ⟨d,a,t,ha,rfl⟩
  have h := Metric.infDist_le_infDist_add_dist (s:=closure markedImage)
    (x:=v) (y:=coefficients (changeOutput a t d.output))
  rw [add_comm] at h
  exact h.trans (add_le_add le_rfl (d.penalty_bound ha t))

theorem signed_scalar (v : Ambient) : markedCost v = sInf (signedCosts v) := by
  obtain ⟨x,hx⟩ := guarded_nonempty
  have hn : (signedCosts v).Nonempty := ⟨_,signed_free v hx⟩
  refine le_antisymm (le_csInf hn (signed_lower v)) ?_
  rw [markedCost,marked_guarded_equal,Metric.infDist_closure,Metric.le_infDist guarded_nonempty]
  exact fun _ hy => csInf_le ⟨_,signed_lower v⟩ (signed_free v hy)

theorem signed_transfer :
    (∀ d : Witness, 0 < weight d.code ∧
      ∃ M : ℝ, ∀ᶠ z in 𝓝 d.code, 0 < weight z ∧ weight z ≤ M) ∧
    (∀ y : Target44, Metric.infDist y.val (closure markedImage) = sInf (signedCosts y.val)) ∧
    IsGreatest (Set.range (fun v : Directions44 => sInf (signedCosts (asVector v)))) chartError ∧
    ∃ C > (0:ℝ), fullError ≤ chartError ∧ chartError ≤ C*fullError := by
  obtain ⟨_,C,hC,_,hc⟩ := chart_linear
  refine ⟨fun d => ⟨d.ready_code.positive,d.ready_code.local_bound⟩,
    fun y => signed_scalar y.val,?_,C,hC,hc⟩
  simp_rw [← signed_scalar]
  exact chart_greatest

end
end StructureCompetition.SignedGluing

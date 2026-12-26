import FourFinal

open Set Filter Topology MF01.General SignBudget Polynomial
namespace MF01.FourBoundary
noncomputable section

def power16Coeffs : Fin 17 → ℝ := fun i => (X ^ 16 : Poly).coeff i.val

theorem power16_membership : power16Coeffs ∈ Bsign true ∧
    power16Coeffs ∉ Bsign false := by
  have hl : power16Coeffs 16 = 1 := by norm_num [power16Coeffs]
  obtain ⟨z,hz⟩ := rawPoly_complete (power_feasible 4)
  have he : rawMap 4 z = power16Coeffs := by
    funext i
    simp [rawMap,hz,power16Coeffs]
  refine ⟨subset_closure ⟨z,he,by simp [hl]⟩,?_⟩
  have hneg : Bsign false ⊆ {v : Fin 17 → ℝ | v 16 ≤ 0} :=
    closure_minimal (by rintro v ⟨x,rfl,h⟩; exact le_of_lt h)
      (isClosed_Iic.preimage (continuous_apply 16))
  intro h
  have hh := hneg h
  change power16Coeffs 16 ≤ 0 at hh
  rw [hl] at hh
  norm_num at hh

theorem Bsign_false_nonempty : (Bsign false).Nonempty := by
  let b : Signs := fun _ => false
  obtain ⟨z,hz⟩ := rawChamber_nonempty b
  have h := rawChamber_lead b hz
  exact ⟨rawMap 4 z,subset_closure ⟨z,rfl,by simpa [b] using h⟩⟩

/-- Every real linear norm on the seventeen coefficient coordinates is covered:
the coordinate isomorphism is automatically continuous in both directions
by finite dimensionality. No compatibility assumption is supplied by the caller. -/
theorem power16_norm_distances {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (e : (Fin 17 → ℝ) ≃ₗ[ℝ] V) :
    Metric.infDist (e power16Coeffs) (e '' Bsign true) = 0 ∧
      0 < Metric.infDist (e power16Coeffs) (e '' Bsign false) := by
  have hclosed : IsClosed (e '' Bsign false) :=
    e.toContinuousLinearEquiv.toHomeomorph.isClosed_image.mpr isClosed_closure
  refine ⟨Metric.infDist_zero_of_mem (mem_image_of_mem e power16_membership.1),?_⟩
  apply (Metric.infDist_pos_iff_notMem_closure (Bsign_false_nonempty.image e)).mp
  rw [hclosed.closure_eq]
  rintro ⟨p,hp,he⟩
  exact power16_membership.2 (e.injective he ▸ hp)

#print axioms power16_membership
#print axioms power16_norm_distances
end
end MF01.FourBoundary

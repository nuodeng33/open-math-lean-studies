module

public import Extensions.Chart34
public import Extensions.MultiplicationOpen
import all MatrixCertificates.MultiplicationRank32Coefficients

/-! Transfer the sampled neighborhoods to unrestricted real coefficients. -/
@[expose] public section

namespace MultiplicationBudget.Chart
open Polynomial Filter Topology
open scoped Matrix
set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

theorem coefficients34_interior : Set.range coeff34 ∈ 𝓝 (coeff34 0) := by
  have hc : Continuous Rank32.grid.mulVec :=
    Rank32.grid.mulVecLin.continuous_of_finiteDimensional
  have he (v) : Rank32.grid *ᵥ coeff34 v = sampleMap v := grid34 v
  have hp : Rank32.grid.mulVec ⁻¹' Set.range sampleMap ∈ 𝓝 (coeff34 0) := by
    apply hc.continuousAt.preimage_mem_nhds
    rw [he]
    exact sample_image_interior
  apply Filter.mem_of_superset hp
  rintro u ⟨v,hv⟩
  exact ⟨v,Rank32.grid_inj ((he v).trans hv)⟩

theorem neighbourhood34 :
    ∀ᶠ u in 𝓝 (coeff34 0), ∃ p : ℝ[X], p.natDegree ≤ 32 ∧
      Computes (inputs ℝ) 6 p ∧ ∀ i : Fin 33, p.coeff i.val = u i := by
  filter_upwards [coefficients34_interior] with u hu
  obtain ⟨v,rfl⟩ := hu
  exact ⟨poly34 v,(poly34_computed v).2,(poly34_computed v).1,fun _ => rfl⟩

end MultiplicationBudget.Chart

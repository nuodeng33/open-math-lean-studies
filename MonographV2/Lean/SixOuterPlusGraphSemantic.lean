import SixOuterPlusFamilyAssembly
import SixOuterMinusGraphSemantic
namespace ChapterSixVolume
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem sixOuterPlus_ends : ∀ i : Fin 12, sixOuterPlusMapFn sixTauEnds[i.val]! = sixOuterPlusEnds[i.val]! := by decide +kernel

theorem sixOuterPlus_inputs : ∀ i : Fin 38, i.val ≠ 12 → i.val ≠ 13 → i.val ≠ 15 →
    sixOuterPlusOps[sixOuterPlusMapFn i.val]? = some (.input (sixOuterSourceIndex i.val)) := by decide +kernel

theorem sixOuterPlus_actualResidual (z v : ℕ → ℝ) (hv : GraphRealizes sixOuterPlusOps z v) (i : Fin 12) :
    v sixOuterPlusEnds[i.val]! = sixTauActualResidual (fun j => v (sixOuterPlusMapFn j)) i := by
  rw [← sixOuterPlus_ends i, ← graphEmbedding_real _ _ _ sixTau_topological sixOuterPlus_embeds _ _ hv
    _ (sixTau_end_inBounds i)]
  exact sixTauGraph_actual_residual _ _ (sixTau_realizes _) i

theorem sixOuterPlus_ordinaryInput (z v : ℕ → ℝ) (hv : GraphRealizes sixOuterPlusOps z v)
    (i : Fin 38) (h12 : i.val ≠ 12) (h13 : i.val ≠ 13) (h15 : i.val ≠ 15) :
    v (sixOuterPlusMapFn i.val) = z (sixOuterSourceIndex i.val) :=
  hv _ _ (sixOuterPlus_inputs i h12 h13 h15)

theorem sixOuterPlus_preprocessed (z v : ℕ → ℝ) (hv : GraphRealizes sixOuterPlusOps z v) :
    v (sixOuterPlusMapFn 12) = z 11 * z 12 ∧
    v (sixOuterPlusMapFn 13) = z 11 ^ 2 * z 13 ∧
    v (sixOuterPlusMapFn 15) = (1 : ℝ) * z 11 ^ 2 := by
  have h11 : v 11 = z 11 := hv 11 (.input 11) (by decide +kernel)
  have h12 : v 12 = z 12 := hv 12 (.input 12) (by decide +kernel)
  have h13 : v 13 = z 13 := hv 13 (.input 13) (by decide +kernel)
  have h38 := hv 38 (.mul 11 12) (by decide +kernel)
  have h39 := hv 39 (.mul 11 11) (by decide +kernel)
  have h40 := hv 40 (.mul 13 39) (by decide +kernel)
  rw [show sixOuterPlusMapFn 12 = 38 by decide +kernel,
      show sixOuterPlusMapFn 13 = 40 by decide +kernel,
      show sixOuterPlusMapFn 15 = 39 by decide +kernel]
  simp only [graphOpReal] at h38 h39 h40
  rw [h38,h40,h39,h11,h12,h13]
  constructor
  · rfl
  · constructor <;> ring

#print axioms sixOuterPlus_actualResidual
#print axioms sixOuterPlus_ordinaryInput
#print axioms sixOuterPlus_preprocessed
end
end ChapterSixVolume

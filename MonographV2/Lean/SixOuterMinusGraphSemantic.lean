import SixOuterMinusFamilyAssembly
namespace ChapterSixVolume
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def sixOuterSourceIndex (i : ℕ) : ℕ :=
  if i = 11 then 36 else if 16 ≤ i ∧ i ≤ 36 then i-1 else i

theorem sixTau_end_inBounds : ∀ i : Fin 12, sixTauEnds[i.val]! < sixTauOps.size := by decide +kernel


theorem sixOuterMinus_ends : ∀ i : Fin 12, sixOuterMinusMapFn sixTauEnds[i.val]! = sixOuterMinusEnds[i.val]! := by decide +kernel

theorem sixOuterMinus_inputs : ∀ i : Fin 38, i.val ≠ 12 → i.val ≠ 13 → i.val ≠ 15 →
    sixOuterMinusOps[sixOuterMinusMapFn i.val]? = some (.input (sixOuterSourceIndex i.val)) := by decide +kernel

theorem sixOuterMinus_actualResidual (z v : ℕ → ℝ) (hv : GraphRealizes sixOuterMinusOps z v) (i : Fin 12) :
    v sixOuterMinusEnds[i.val]! = sixTauActualResidual (fun j => v (sixOuterMinusMapFn j)) i := by
  rw [← sixOuterMinus_ends i, ← graphEmbedding_real _ _ _ sixTau_topological sixOuterMinus_embeds _ _ hv
    _ (sixTau_end_inBounds i)]
  exact sixTauGraph_actual_residual _ _ (sixTau_realizes _) i

theorem sixOuterMinus_ordinaryInput (z v : ℕ → ℝ) (hv : GraphRealizes sixOuterMinusOps z v)
    (i : Fin 38) (h12 : i.val ≠ 12) (h13 : i.val ≠ 13) (h15 : i.val ≠ 15) :
    v (sixOuterMinusMapFn i.val) = z (sixOuterSourceIndex i.val) :=
  hv _ _ (sixOuterMinus_inputs i h12 h13 h15)

theorem sixOuterMinus_preprocessed (z v : ℕ → ℝ) (hv : GraphRealizes sixOuterMinusOps z v) :
    v (sixOuterMinusMapFn 12) = z 11 * z 12 ∧
    v (sixOuterMinusMapFn 13) = z 11 ^ 2 * z 13 ∧
    v (sixOuterMinusMapFn 15) = (-1 : ℝ) * z 11 ^ 2 := by
  have h11 : v 11 = z 11 := hv 11 (.input 11) (by decide +kernel)
  have h12 : v 12 = z 12 := hv 12 (.input 12) (by decide +kernel)
  have h13 : v 13 = z 13 := hv 13 (.input 13) (by decide +kernel)
  have h38 := hv 38 (.mul 11 12) (by decide +kernel)
  have h39 := hv 39 (.mul 11 11) (by decide +kernel)
  have h40 := hv 40 (.mul 13 39) (by decide +kernel)
  rw [show sixOuterMinusMapFn 12 = 38 by decide +kernel,
      show sixOuterMinusMapFn 13 = 40 by decide +kernel,
      show sixOuterMinusMapFn 15 = 43 by decide +kernel]
  simp only [graphOpReal] at h38 h39 h40
  have h41 := hv 41 (.const (-1) 1) (by decide +kernel)
  have h42 := hv 42 (.mul 11 41) (by decide +kernel)
  have h43 := hv 43 (.mul 11 42) (by decide +kernel)
  simp only [graphOpReal] at h41 h42 h43
  rw [h38,h40,h39,h43,h42,h41,h11,h12,h13]
  constructor
  · rfl
  · constructor <;> ring

#print axioms sixOuterMinus_actualResidual
#print axioms sixOuterMinus_ordinaryInput
#print axioms sixOuterMinus_preprocessed

end
end ChapterSixVolume

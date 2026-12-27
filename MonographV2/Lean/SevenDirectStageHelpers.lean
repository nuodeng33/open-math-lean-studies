import SevenDirectMM8
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def sevenGraphActiveIndex : Fin 36 → ℕ := ![40,38,37,36,35,34,33,32,31,30,29,28,27,26,25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,3]

theorem sevenGraphActiveIndex_coverage :
    ∀ j : Fin 45, (3≤j.val ∧ j.val≤40 ∧ j.val≠4 ∧ j.val≠39) →
      ∃ i : Fin 36, sevenGraphActiveIndex i=j.val := by
  decide +kernel

theorem sevenConeGraphInputActual (x v : ℕ → ℝ)
    (hg : GraphRealizes sevenConeOps x v) (i : Fin 75) : v i.val=x i.val := by
  have hi : ∀ j : Fin 75, sevenConeOps[j.val]? = some (.input j.val) := by decide +kernel
  exact hg i.val (.input i.val) (hi i)

theorem sevenConeResidualEndActual (v : ℕ → ℝ) (i : Fin 36) :
    sevenRawValue sevenConeLitresidual[i.val]! v = v (sevenConeEnds[i.val]!) := by
  fin_cases i <;> rfl

theorem sevenCubeGraphInputActual (x v : ℕ → ℝ)
    (hg : GraphRealizes sevenCubeOps x v) (i : Fin 75) : v i.val=x i.val := by
  have hi : ∀ j : Fin 75, sevenCubeOps[j.val]? = some (.input j.val) := by decide +kernel
  exact hg i.val (.input i.val) (hi i)

theorem sevenCubeResidualEndActual (v : ℕ → ℝ) (i : Fin 36) :
    sevenRawValue sevenCubeLitresidual[i.val]! v = v (sevenCubeEnds[i.val]!) := by
  fin_cases i <;> rfl

end
end ChapterSixVolume

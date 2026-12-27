import SevenOriginalGraphData
import SixTauGraphSemanticsBase
import SevenOriginalResidual
open Polynomial MultiplicationBudget Set
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 3000000

/-- Exact guard nodes checked directly against the pinned DAG, without
linear search through each original node. -/
theorem sevenConeGuardActual (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    v (sevenConeEnds[36]!) =
      g7 (x 0) (x 4) (sevenW (fun i : Fin 37 => x i.val) 1 (x 5))
        (sevenD (fun i : Fin 37 => x i.val)) (sevenE (fun i : Fin 37 => x i.val) 1) := by
  have he : sevenConeEnds[36]! = 101 := by decide +kernel
  rw [he]
  have h101 := hg 101 (.add 97 100) (by decide +kernel)
  have h100 := hg 100 (.mul 84 99) (by decide +kernel)
  have h99 := hg 99 (.mul 78 98) (by decide +kernel)
  have h98 := hg 98 (.const 2 1) (by decide +kernel)
  have h97 := hg 97 (.sub 96 92) (by decide +kernel)
  have h96 := hg 96 (.sub 89 90) (by decide +kernel)
  have h92 := hg 92 (.mul 4 78) (by decide +kernel)
  have h90 := hg 90 (.mul 0 84) (by decide +kernel)
  have h89 := hg 89 (.add 86 88) (by decide +kernel)
  have h88 := hg 88 (.mul 5 87) (by decide +kernel)
  have h87 := hg 87 (.const 1 4) (by decide +kernel)
  have h86 := hg 86 (.mul 0 85) (by decide +kernel)
  have h85 := hg 85 (.sub 4 84) (by decide +kernel)
  have h84 := hg 84 (.mul 82 83) (by decide +kernel)
  have h83 := hg 83 (.const 1 3) (by decide +kernel)
  have h82 := hg 82 (.sub 81 80) (by decide +kernel)
  have h81 := hg 81 (.const 1 1) (by decide +kernel)
  have h80 := hg 80 (.mul 4 79) (by decide +kernel)
  have h79 := hg 79 (.const 4 1) (by decide +kernel)
  have h78 := hg 78 (.mul 76 77) (by decide +kernel)
  have h77 := hg 77 (.const 4 3) (by decide +kernel)
  have h76 := hg 76 (.mul 0 75) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  have h5 := hg 5 (.input 5) (by decide +kernel)
  have h4 := hg 4 (.input 4) (by decide +kernel)
  have h0 := hg 0 (.input 0) (by decide +kernel)
  simp only [graphOpReal] at h101 h100 h99 h98 h97 h96 h92 h90 h89 h88 h87 h86 h85 h84 h83 h82 h81 h80 h79 h78 h77 h76 h75 h5 h4 h0
  simp only [h101,h100,h99,h98,h97,h96,h92,h90,h89,h88,h87,h86,h85,h84,h83,h82,h81,h80,h79,h78,h77,h76,h75,h5,h4,h0]
  norm_num [g7,sevenW,sevenD,sevenE]
  ring

theorem sevenConeKappaActual (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) : v 21 = x 21 := by
  exact hg 21 (.input 21) (by decide +kernel)

theorem sevenCubeGuardActual (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    v (sevenCubeEnds[36]!) =
      g7 (x 0) (x 4) (sevenW (fun i : Fin 37 => x i.val) (x 5) (x 38))
        (sevenD (fun i : Fin 37 => x i.val)) (sevenE (fun i : Fin 37 => x i.val) (x 5)) := by
  have he : sevenCubeEnds[36]! = 100 := by decide +kernel
  rw [he]
  have h100 := hg 100 (.add 96 99) (by decide +kernel)
  have h99 := hg 99 (.mul 83 98) (by decide +kernel)
  have h98 := hg 98 (.mul 78 97) (by decide +kernel)
  have h97 := hg 97 (.const 2 1) (by decide +kernel)
  have h96 := hg 96 (.sub 95 91) (by decide +kernel)
  have h95 := hg 95 (.sub 88 89) (by decide +kernel)
  have h91 := hg 91 (.mul 4 78) (by decide +kernel)
  have h89 := hg 89 (.mul 0 83) (by decide +kernel)
  have h88 := hg 88 (.add 85 87) (by decide +kernel)
  have h87 := hg 87 (.mul 38 86) (by decide +kernel)
  have h86 := hg 86 (.const 1 4) (by decide +kernel)
  have h85 := hg 85 (.mul 0 84) (by decide +kernel)
  have h84 := hg 84 (.sub 4 83) (by decide +kernel)
  have h83 := hg 83 (.mul 81 82) (by decide +kernel)
  have h82 := hg 82 (.const 1 3) (by decide +kernel)
  have h81 := hg 81 (.sub 5 80) (by decide +kernel)
  have h80 := hg 80 (.mul 4 79) (by decide +kernel)
  have h79 := hg 79 (.const 4 1) (by decide +kernel)
  have h78 := hg 78 (.mul 76 77) (by decide +kernel)
  have h77 := hg 77 (.const 4 3) (by decide +kernel)
  have h76 := hg 76 (.mul 0 75) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  have h38 := hg 38 (.input 38) (by decide +kernel)
  have h5 := hg 5 (.input 5) (by decide +kernel)
  have h4 := hg 4 (.input 4) (by decide +kernel)
  have h0 := hg 0 (.input 0) (by decide +kernel)
  simp only [graphOpReal] at h100 h99 h98 h97 h96 h95 h91 h89 h88 h87 h86 h85 h84 h83 h82 h81 h80 h79 h78 h77 h76 h75 h38 h5 h4 h0
  simp only [h100,h99,h98,h97,h96,h95,h91,h89,h88,h87,h86,h85,h84,h83,h82,h81,h80,h79,h78,h77,h76,h75,h38,h5,h4,h0]
  norm_num [g7,sevenW,sevenD,sevenE]
  ring

theorem sevenCubeKappaActual (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) : v 21 = x 21 := by
  exact hg 21 (.input 21) (by decide +kernel)

#print axioms sevenConeGuardActual
#print axioms sevenCubeGuardActual
#print axioms sevenConeKappaActual
#print axioms sevenCubeKappaActual
end
end ChapterSixVolume

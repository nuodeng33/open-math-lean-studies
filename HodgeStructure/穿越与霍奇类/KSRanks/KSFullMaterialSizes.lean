import KSFullActiveChartInterior

namespace KSMaterial
open CategoryTheory KSActiveChart
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ planeMap surface PairFibre FourFibre)
open KSSpine (PB PM)
open KSNetwork (Nodes regular)
open KSCocycleRows (rows)
open KSAnchorChart (degree)

theorem sizeP : Module.finrank ℂ PairFibre=4 := by
  rw [Module.finrank_matrix]
  simp

theorem sizeF : Module.finrank ℂ FourFibre=16 := by
  change Module.finrank ℂ (Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ)=16
  simp [Module.finrank_pi_fintype]

theorem sizeB : Module.finrank ℂ PB=4 := by
  rw [Module.finrank_linearMap_self]
  exact sizeP

theorem sizeM : Module.finrank ℂ PM=16 := by
  rw [Module.finrank_linearMap_self]
  exact sizeF

end
end KSMaterial
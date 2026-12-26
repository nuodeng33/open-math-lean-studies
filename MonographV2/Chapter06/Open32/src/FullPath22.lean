import MatricesPath22
open MF25.DoubleOrbit.Chart
open Filter Set Polynomial
open scoped Topology
namespace MF25.ChapterSix.OpenRanks.Path22
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
theorem matrix_derivative : Jac (ZMod 101) t_output = mMat := by
  ext i j
  fin_cases i <;> revert j <;> decide +kernel
theorem matrix_inverse : mMat * rMat = 1 := by
  ext i j
  fin_cases i <;> revert j <;> decide +kernel
theorem true_coefficients_open {T : Set E} (hT : T ∈ 𝓝 0) :
    (fun z => coords 57 (HistoryJets.Path22.output (param z))) '' T ∈
      𝓝 (coords 57 (HistoryJets.Path22.output (param 0))) := by
  apply coefficients_open
  apply image_nhds _ rMat (by decide) _ hT
  rw [matrix_derivative,matrix_inverse]
#print axioms true_coefficients_open
end MF25.ChapterSix.OpenRanks.Path22

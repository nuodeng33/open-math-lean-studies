import JetWords.Gamma
import JetWords.Omega
import JetWords.AllOuter
import SixSourceVolumeFinalBridge
import WeightedBoxes

/-! The degree-32 assertion of Proposition 6.6, on the full coefficient cube. -/
namespace JetWords.Six
open ChapterSixVolume MeasureTheory Set
open scoped ENNReal

theorem six_exact_circuit_volume :
    ENNReal.ofReal (99997403/100000000 : ℝ) <
      volume (sixOriginalCovered ∩ sixOriginalCube) / volume sixOriginalCube :=
  sixOriginal_volume_from_regime_circuits gamma_dominant CaseO00.omega_dominant q_dominant

theorem six_unit :
    ENNReal.ofReal (99997403/100000000 : ℝ) < coverageFraction 32 6 (centeredRowsBox 32 1) := by
  have hcube : centeredRowsBox 32 1 = sixOriginalCube := by
    rw [centeredRowsBox_one]
    ext x
    change (∀ i, |x i| ≤ 1) ↔ x ∈ univ.pi (fun _ => Icc (-1:ℝ) 1)
    rw [Set.mem_univ_pi]
    exact forall_congr' fun _ => abs_le
  have hit : coveredRows 32 6 sixOriginalCube = sixOriginalCovered ∩ sixOriginalCube := by
    rw [inter_comm]
    rfl
  rw [hcube,coverageFraction,hit]
  exact six_exact_circuit_volume

theorem six_all_scales (L : ℝ) (hL : 0 < L) :
    (99997403/100000000 : ℝ) < (coverageFraction 32 6 (centeredRowsBox 32 L)).toReal := by
  rw [centeredRowsBox_fraction 32 6 L hL]
  have bounded : coverageFraction 32 6 (centeredRowsBox 32 1) ≠ ∞ := by
    apply ne_of_lt
    apply lt_of_le_of_lt _ ENNReal.one_lt_top
    unfold coverageFraction
    have sub : coveredRows 32 6 (centeredRowsBox 32 1) ⊆ centeredRowsBox 32 1 :=
      fun _ h => h.1
    exact (ENNReal.div_le_div_right (measure_mono sub) _).trans ENNReal.div_self_le_one
  have result := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top bounded).mpr six_unit
  rwa [ENNReal.toReal_ofReal (by positivity)] at result

#print axioms six_exact_circuit_volume
#print axioms six_all_scales
end JetWords.Six

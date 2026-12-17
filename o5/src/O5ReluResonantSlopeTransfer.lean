module

public import O5AnalyticSlopeSchema
public import Mathlib.Analysis.MeanInequalitiesPow

@[expose] public section

/-! Transfer a genuine quartic sphere slope back through physical (9).
This algebra isolates where the admissible exponent must be at least
one half, and why the correction error gives exactly a square-root speed. -/
open MAIS.O5AnalyticSlope
namespace MAIS.O5ResonantTransfer

theorem physical_slope_from_quartic_errors
    {H l P D s C A α : ℝ} (hH : l ≤ H) (hD : 0 ≤ D)
    (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hα : 1/2 ≤ α) (hα' : α ≤ 1)
    (hEq : |H-P| ≤ C*s) (hSlope : |P-l|^α ≤ A*(D+C*s)) :
    (H-l)^α ≤ (1+A+C^α+A*C)*(D+Real.sqrt s) := by
  have hα₀ := (by norm_num : (0:ℝ) ≤ 1/2).trans hα
  have hhalf : (0:ℝ) ≤ 1/2 := by norm_num
  have hPowS : s^α ≤ Real.sqrt s := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge' hs hs' hhalf hα
  have hRoot : s ≤ Real.sqrt s := by
    calc
      s = s^(1:ℝ) := (Real.rpow_one s).symm
      _ ≤ s^(1/2:ℝ) := Real.rpow_le_rpow_of_exponent_ge' hs hs' hhalf (by norm_num)
      _ = Real.sqrt s := (Real.sqrt_eq_rpow s).symm
  have hP : (H-l)^α ≤ |H-P|^α+|P-l|^α := by
    calc
      _ ≤ (|H-P|+|P-l|)^α := by
        apply Real.rpow_le_rpow (sub_nonneg.mpr hH) ?_ hα₀
        simpa only [abs_of_nonneg (sub_nonneg.mpr hH), show H-P+(P-l)=H-l by ring] using
          abs_add_le (H-P) (P-l)
      _ ≤ _ := Real.rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg _) hα₀ hα'
  have hErr : |H-P|^α ≤ C^α*Real.sqrt s := by
    calc
      _ ≤ (C*s)^α := Real.rpow_le_rpow (abs_nonneg _) hEq hα₀
      _ = C^α*s^α := Real.mul_rpow hC hs
      _ ≤ _ := mul_le_mul_of_nonneg_left hPowS (Real.rpow_nonneg hC _)
  have hLin : A*(D+C*s) ≤ A*D+(A*C)*Real.sqrt s := by
    calc
      _ = A*D+(A*C)*s := by ring
      _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left hRoot (mul_nonneg hA hC)) _
  have hN : 0 ≤ C^α := Real.rpow_nonneg hC _
  have hR := Real.sqrt_nonneg s
  have hPart := (add_le_add hErr (hSlope.trans hLin))
  have hd : A*D ≤ (1+A+C^α+A*C)*D :=
    mul_le_mul_of_nonneg_right (by nlinarith only [hN,mul_nonneg hA hC]) hD
  have hR' : (C^α+A*C)*Real.sqrt s ≤ (1+A+C^α+A*C)*Real.sqrt s :=
    mul_le_mul_of_nonneg_right (by linarith only [hA]) hR
  linarith only [hP,hPart,hd,hR',
    show (1+A+C^α+A*C)*(D+Real.sqrt s) =
      (1+A+C^α+A*C)*D+(1+A+C^α+A*C)*Real.sqrt s by ring,
    show (C^α+A*C)*Real.sqrt s = C^α*Real.sqrt s+(A*C)*Real.sqrt s by ring]

theorem physical_slope_high_speed {H l D s C α : ℝ}
    (hH : l ≤ H) (hClose : H-l ≤ 1) (hD : 1 ≤ D) (hK : 1 ≤ C)
    (hα : 0 ≤ α) :
    (H-l)^α ≤ C*(D+Real.sqrt s) := by
  calc
    _ ≤ (1:ℝ)^α := Real.rpow_le_rpow (sub_nonneg.mpr hH) hClose hα
    _ = 1 := Real.one_rpow _
    _ ≤ D+Real.sqrt s := hD.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
    _ ≤ _ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hK
        (by linarith only [hD,Real.sqrt_nonneg s] : 0 ≤ D+Real.sqrt s)

#print axioms physical_slope_from_quartic_errors
end MAIS.O5ResonantTransfer
